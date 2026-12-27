import RegularDissection.LatticePatch

/-! A word specifies the residues of a finite height profile. -/
namespace RegularDissection.Tri
variable {m n : ℕ} {u v : Word} {f g : Height}

def Profile (m : ℕ) (u : Word) (f : Height) : Prop :=
  ∀ i : ℕ, ∀ hi : i < u.length, f i ≡ u[i] [ZMOD m]

theorem col_nat {i : ℕ} (h : i < n) : Col n i := by unfold Col; omega

theorem col_int {x : ℤ} (h : Col n x) : ∃ i : ℕ, i < n ∧ x = i := by
  unfold Col at h
  exact ⟨x.toNat,by omega,by omega⟩

theorem Profile.constant (m n : ℕ) (a : ℤ) :
    Profile m (List.replicate n a) (fun _ => a) := by
  intro i hi
  rw [List.getElem_replicate]

theorem Profile.stair (m n : ℕ) (a : ℤ) : Profile m (Tri.stair a n) (fun x => a-x) := by
  induction n generalizing a with
  | zero => intro i hi; simp at hi
  | succ n ih =>
    rw [Tri.stair]
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ,show a-((i+1:ℕ):ℤ)=a-1-i by omega]
      exact ih _ _ (Nat.lt_of_succ_lt_succ hi)

theorem Profile.matching (hf : Profile m u f) (hg : Profile m u g) :
    ∀ x, Col u.length x → f x ≡ g x [ZMOD m] := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := col_int hx
  exact (hf i hi).trans (hg i hi).symm

theorem Profile.shift (hf : Profile m u f) {r : ℤ} (hr : (m:ℤ) ∣ r) :
    Profile m u (fun x => f x+r) :=
  fun i hi => (Int.add_modEq_left_iff.mpr hr).trans (hf i hi)

def splice (n : ℕ) (f g : Height) : Height := fun x => if x < n then f x else g (x-n)

theorem splice_left {x : ℤ} (hx : Col n x) (f g : Height) : splice n f g x = f x :=
  ite_eq_left hx.2

theorem splice_right {x : ℤ} (hx : 0 ≤ x) (f g : Height) (n : ℕ) :
    splice n f g (x+n) = g x := by rw [splice,ite_eq_right (by omega),add_sub_cancel_right]

theorem Profile.append (hf : Profile m u f) (hg : Profile m v g) :
    Profile m (u++v) (splice u.length f g) := by
  intro i hi
  by_cases h : i < u.length
  · rw [List.getElem_append_left h,splice_left (col_nat h)]
    exact hf i h
  have hl : u.length ≤ i := by omega
  rw [List.getElem_append_right hl,splice,ite_eq_right (by omega),← Nat.cast_sub hl]
  exact hg _ _

def upside (n : ℕ) (f : Height) : Height := fun x => -f (n-1-x)

theorem Profile.dual (hf : Profile m u f) :
    Profile m (Tri.dual u) (upside u.length f) := by
  intro i hi
  unfold Tri.dual at hi ⊢
  have h : i < u.length := by simpa using hi
  rw [List.getElem_map,List.getElem_reverse,upside,Int.neg_modEq_neg]
  have he : (u.length:ℤ) - 1 - i = ((u.length-1-i:ℕ):ℤ) := by omega
  rw [he]
  exact hf _ _

end RegularDissection.Tri
