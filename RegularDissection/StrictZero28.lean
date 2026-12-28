import RegularDissection.StrictAverages28

open MeasureTheory Finset
noncomputable section
namespace RegularDissection.Frame.Central
open Direct Schedule
variable {G : Diagram} {m : ℕ} [NeZero m] {D : Fin m → ℂ → ℝ} {M T : ℝ}

theorem symm_small (G : Diagram) (bound : ∀ a x, |D a x| ≤ M) (a : Fin m) (x : ℂ) :
    |symm G D a x| ≤ M := by
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  unfold symm
  rw [abs_mul,abs_of_pos (inv_pos.mpr mp)]
  have h : (∑ j : Fin m, |D (j+a) (G.rot j.val x)|) ≤ ∑ _j : Fin m, M :=
    sum_le_sum fun j _ => bound _ _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans h)
    (inv_pos.mpr mp).le).trans_eq (inv_mul_cancel_left₀ mp.ne' _)

omit [NeZero m] in
theorem symm_support (G : Diagram) (supp : ∀ a x, D a x ≠ 0 → ‖x‖ ≤ T)
    (a : Fin m) (x : ℂ) (h : symm G D a x ≠ 0) : ‖x‖ ≤ T := by
  by_contra b
  apply h
  unfold symm
  rw [sum_eq_zero,mul_zero]
  intro j _
  by_contra t
  exact b (by simpa only [G.rot_norm] using supp _ _ t)

/-- A common zero integral per direction follows from just the row
    equations. Neither unsigned positivity nor symmetry of D is needed. -/
theorem symm_zero (G : Diagram) (int : ∀ a, Integrable (D a))
    (row : ∀ i x, (∑ a ∈ labels m G.p i, D a x) = 0) (a : Fin m) :
    (∫ x, symm G D a x) = 0 := by
  have z : (fun x => ∑ a, D a x) = fun _ => 0 :=
    funext fun x => labels_zero _ (fun i => row i x)
  rw [symm_mean G int,z,integral_zero,mul_zero]

theorem symm_layers (hp : G.p ∣ m) (hq : G.q ∣ m) (ht : (m:ℝ)*G.t=2*Real.pi)
    (row : ∀ i x, (∑ a ∈ labels m G.p i, D a x) = 0)
    (col : ∀ i y, (∑ a ∈ labels m G.q i, D a (y-ray G.z G.t a.val)) = 0) :
    (∀ i x, (∑ a ∈ labels m G.p i, symm G D a x) = 0) ∧
    (∀ i y, (∑ a ∈ labels m G.q i, symm G D a (y-ray G.z G.t a.val)) = 0) :=
  ⟨fun i x => symm_rows G hp i x (fun _ => row _ _),
   fun i y => symm_cols G hq ht i y (fun _ => col _ _)⟩

end RegularDissection.Frame.Central
