import RegularDissection.RayLayout

/-! A width-one strip is a letter. Equal strips in m adjacent positions
may all be changed to another common value by horizontal bars.
We keep the geometric relation abstract until it is needed. -/
namespace RegularDissection.Bands

structure Moves (A : Type*) (m : ℕ) where
  act : List A → List A → Prop
  refl : ∀ u, act u u
  symm : ∀ {u v}, act u v → act v u
  trans : ∀ {u v w}, act u v → act v w → act u w
  append : ∀ {u v x y}, act u v → act x y → act (u++x) (v++y)
  size : ∀ {u v}, act u v → u.length = v.length
  same : ∀ i j, act (List.replicate m i) (List.replicate m j)

namespace Moves
variable {A : Type*} {m : ℕ} (R : Moves A m) {u v w x y : List A}

theorem left (h : R.act u v) (x : List A) : R.act (x++u) (x++v) := R.append (R.refl x) h
theorem right (h : R.act u v) (x : List A) : R.act (u++x) (v++x) := R.append h (R.refl x)

variable [Zero A]
def pad (m k : ℕ) : List A := List.replicate (m*k) 0

@[simp] theorem pad_len (m k : ℕ) : (pad (A := A) m k).length = m*k := List.length_replicate
@[simp] theorem pad_zero (m : ℕ) : pad (A := A) m 0 = [] := by simp [pad]
@[simp] theorem pad_one (m : ℕ) : pad (A := A) m 1 = List.replicate m 0 := by simp [pad]
theorem pad_add (m i j : ℕ) : pad (A := A) m (i+j) = pad m i ++ pad m j := by
  rw [pad,pad,pad,Nat.mul_add,List.replicate_add]

theorem slide (u : List A) (k : ℕ) : R.act (u ++ pad m k) (pad m k ++ u) := by
  have pass (i : A) : R.act ([i] ++ pad m 1) (pad m 1 ++ [i]) := by
    rw [pad_one]
    have h : [i] ++ List.replicate m i = List.replicate m i ++ [i] := by
      rw [← List.replicate_one (a := i),← List.replicate_add,← List.replicate_add,Nat.add_comm]
    exact R.trans (R.left (R.same 0 i) [i]) (by rw [h]; exact R.right (R.same i 0) _)
  have step (w : List A) : R.act (w ++ pad m 1) (pad m 1 ++ w) := by
    induction w with
    | nil => simp; exact R.refl _
    | cons i w ih =>
      apply R.trans (R.left ih [i])
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using R.right (pass i) w
  induction k with
  | zero => simp; exact R.refl _
  | succ k ih =>
    rw [pad_add]
    simpa only [List.append_assoc] using
      (show R.act ((u ++ pad m k) ++ pad m 1) (pad m k ++ (pad m 1 ++ u))
        from R.trans (R.right ih _) (by rw [List.append_assoc]; exact R.left (step u) _))

def Stable (u v : List A) := ∃ k l : ℕ, R.act (pad m k ++ u) (pad m l ++ v)

theorem stable (h : R.act u v) : R.Stable u v := ⟨0,0,h⟩

theorem stable_symm (h : R.Stable u v) : R.Stable v u := by
  obtain ⟨k,l,h⟩ := h
  exact ⟨l,k,R.symm h⟩

theorem stable_trans (h : R.Stable u v) (g : R.Stable v w) : R.Stable u w := by
  obtain ⟨i,j,h⟩ := h
  obtain ⟨k,l,g⟩ := g
  refine ⟨k+i,j+l,?_⟩
  have he : pad m k ++ (pad m j ++ v) = pad m j ++ (pad m k ++ v) := by
    rw [← List.append_assoc,← List.append_assoc,← pad_add,← pad_add,Nat.add_comm]
  rw [pad_add,pad_add,List.append_assoc,List.append_assoc]
  exact R.trans (R.left h _) (by rw [he]; exact R.left g _)

theorem stable_append (h : R.Stable u v) (g : R.Stable x y) : R.Stable (u++x) (v++y) := by
  apply R.stable_trans (v := v++x)
  · obtain ⟨k,l,h⟩ := h
    exact ⟨k,l,by simpa only [List.append_assoc] using R.right h x⟩
  obtain ⟨k,l,g⟩ := g
  refine ⟨k,l,?_⟩
  have h₁ : R.act (pad m k ++ (v++x)) (v ++ (pad m k ++ x)) := by
    simpa only [List.append_assoc] using R.right (R.symm (R.slide v k)) x
  have h₂ : R.act (v ++ (pad m l ++ y)) (pad m l ++ (v++y)) := by
    simpa only [List.append_assoc] using R.right (R.slide v l) y
  exact R.trans h₁ (R.trans (R.left g v) h₂)

theorem erase (a : A) : R.Stable (List.replicate m a) [] := by
  refine ⟨0,1,?_⟩
  rw [pad_zero,pad_one,List.nil_append,List.append_nil]
  exact R.same a 0

end Moves
end RegularDissection.Bands
