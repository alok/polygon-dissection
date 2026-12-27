import RegularDissection.WideChart

/-! A geometric paving gives the desired orbit count, without choosing
representatives on exceptional lines. -/
noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.Bands
variable {n s : ℕ} {A : Plane} {S T : Set XY} {F : Chart}

theorem Chart.piece_add (F : Chart) (hd : Disjoint S T) :
    F.piece S + F.piece T = F.piece (S ∪ T) := by
  funext x
  simp only [Chart.piece,Pi.add_apply,mark_apply,mem_preimage,mem_union]
  have hs : F x ∈ S → F x ∉ T := fun hv => disjoint_left.mp hd hv
  split_ifs <;> grind

theorem Chart.piece_bar (F : Chart) {m : ℕ} {u : Plane}
    (ins : ∀ p ∈ S, ∀ i : Fin m, p + i.val • F.step u ∈ T)
    (cov : ∀ z ∈ T, ∃ p ∈ S, ∃ i : Fin m, p + i.val • F.step u = z)
    (uniq : ∀ p ∈ S, ∀ q ∈ S, ∀ i j : Fin m,
      p + i.val • F.step u = q + j.val • F.step u → i = j) :
    F.piece T = ∑ i : Fin m, shift ((i.val:ℝ) • u) (F.piece S) := by
  funext x
  simp only [Chart.piece,Finset.sum_apply,shift,mark_apply,mem_preimage,F.sub_nsmul]
  by_cases ht : F x ∈ T
  · obtain ⟨p,hp,i,he⟩ := cov _ ht
    rw [ite_eq_left ht,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [← he,add_sub_cancel_right,ite_eq_left hp]
    intro j _ hj
    apply ite_eq_right
    intro hx
    exact hj (uniq _ hx p hp j i ((sub_add_cancel _ _).trans he.symm))
  rw [ite_eq_right ht]
  symm
  apply Finset.sum_eq_zero
  intro i _
  apply ite_eq_right
  intro hx
  exact ht (by simpa only [sub_add_cancel] using ins _ hx i)

theorem Paved.orbit [NeZero n] (h : Paved (s+2) (F.allowed n A) S)
    (ha : reflectLinear A = -A) : OrbitTiling n (Tri.rays n s A) (F.piece S) := by
  induction h with
  | empty =>
    rw [Chart.piece,preimage_empty]
    exact OrbitTiling.empty _ _
  | union _ _ hd h₁ h₂ =>
    rw [← F.piece_add hd]
    exact h₁.add h₂
  | bar hd hs ins cov uniq =>
    obtain ⟨u,hu,rfl⟩ := hd
    rw [F.piece_bar ins cov uniq]
    exact Tri.straight ha hu (F.rule hs) _

end RegularDissection.Bands
