import RegularDissection.Select

/-! Group the source count by the two endpoints before projecting to the plane. -/
noncomputable section
open Pentagon Set
namespace RegularDissection.Blocks
variable {a b : ℕ} [NeZero a] [NeZero b] {M : Type*} [AddCommMonoid M]

def copies (a b : ℕ) [NeZero b] (w : Plane → M) (x : Plane) :=
  ∑ i : Fin a, (w (spin (-high b i) x) + w (reflectLinear (spin (-high b i) x)))

omit [NeZero a] in
theorem copies_add (u w : Plane → M) (x : Plane) :
    copies a b (u + w) x = copies a b u x + copies a b w x := by
  rw [copies,copies,copies,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => add_add_add_comm _ _ _ _

theorem copies_high (w : Plane → M) (k : Fin a) (x : Plane) :
    copies a b w (spin (-high b k) x) = copies a b w x := by
  simp only [copies,← spin_add,← neg_add,← high_add]
  exact Equiv.sum_comp (Equiv.addRight k) (fun i =>
    w (spin (-high b i) x) + w (reflectLinear (spin (-high b i) x)))

theorem copies_reflect (w : Plane → M) (x : Plane) :
    copies a b w (reflectLinear x) = copies a b w x := by
  have eq (i : Fin a) : spin (-high b i) (reflectLinear x) =
      reflectLinear (spin (-high b (-i)) x) := by rw [high_neg,Steps.reflect_index,neg_neg]
  simp only [copies,eq,Steps.reflect_twice]
  rw [← Equiv.sum_comp (Equiv.neg (Fin a)) (fun i =>
    w (spin (-high b i) x) + w (reflectLinear (spin (-high b i) x)))]
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem copies_branch (w : Plane → M) (i : Index a) (x : Plane) :
    copies a b w (branch b i x) = copies a b w x := by
  rcases i with ⟨i,_|_⟩
  · exact copies_high _ _ _
  change copies a b w (reflectLinear (spin (-high b i) x)) = _
  rw [copies_reflect,copies_high]

namespace Steps
variable (D : Steps a b) (E : Set Plane)

def ends (w : Plane → M) (x : Plane) := w x + w (D.G.symm x)

theorem count_copies (x : Plane) :
    D.count E x = copies a b (D.ends (mark E)) x := by
  rw [count_total,total,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_prod_type,
    Fintype.sum_prod_type,← Finset.sum_add_distrib,copies]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,Fintype.sum_bool]
  simp only [IsometryEquiv.symm_symm,true_out,true_in,false_out,false_in,ends]
  ac_rfl

theorem count_branch (i : Index a) (x : Plane) :
    D.count E (branch b i x) = D.count E x := by
  rw [count_copies,count_copies,copies_branch]

theorem count_back (t : Label a) (x : Plane) :
    D.count E ((D.slot t).symm x) = if t.1 = t.2.2 then D.count E x else D.count E (D.G x) := by
  have h := D.count_branch E t.2 ((D.slot t).symm x)
  rw [← h]
  split
  · rename_i e
    rw [slot,ite_eq_left e,IsometryEquiv.apply_symm_apply]
  rename_i e
  rw [slot,ite_eq_right e]
  simp

end Steps
end RegularDissection.Blocks
