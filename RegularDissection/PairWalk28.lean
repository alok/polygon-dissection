import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace RegularDissection.Frame

noncomputable def travel28 (w : ℕ → ℂ) (k : ℕ) := ∑ j ∈ range k, w j

theorem travel_next28 (w : ℕ → ℂ) (k : ℕ) :
    travel28 w (k+1) = travel28 w k + w k := sum_range_succ _ _

/-- The displacement after each pair depends only on the residuals,
    with no estimate required on the second individual steps. -/
theorem pair_sum28 (w : ℕ → ℂ) (n : ℕ) :
    travel28 w (2*n) = ∑ i ∈ range n, (w (2*i) + w (2*i+1)) := by
  induction n with
  | zero => simp [travel28]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, travel_next28,travel_next28,
      ih,sum_range_succ,add_assoc]

theorem pair_error28 (w : ℕ → ℂ) {n : ℕ} {E : ℝ}
    (he : ∀ i < n, ‖w (2*i)+w (2*i+1)‖ ≤ E) {j : ℕ} (hj : j ≤ n) :
    ‖travel28 w (2*j)‖ ≤ (j:ℝ)*E := by
  rw [pair_sum28]
  calc
    _ ≤ ∑ i ∈ range j, ‖w (2*i)+w (2*i+1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range j, E := sum_le_sum fun i hi => he i ((mem_range.mp hi).trans_le hj)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

/-- Include the next unpaired step, even after all n pairs.
    Coordinates are measured in any orthonormal frame aligned with the sector. -/
theorem pair_prefix28 (w : ℕ → ℂ) {n : ℕ} {U V E : ℝ}
    (he : ∀ i < n, ‖w (2*i)+w (2*i+1)‖ ≤ E)
    {j : ℕ} (hj : j ≤ n) (hu : ‖w (2*j)‖ ≤ U) (hv : |(w (2*j)).im| ≤ V) :
    ‖travel28 w (2*j)‖ ≤ (j:ℝ)*E ∧
    ‖travel28 w (2*j+1)‖ ≤ (j:ℝ)*E+U ∧
    |(travel28 w (2*j+1)).im| ≤ (j:ℝ)*E+V := by
  have b := pair_error28 w he hj
  rw [travel_next28,Complex.add_im]
  exact ⟨b,(norm_add_le _ _).trans (add_le_add b hu),
    (abs_add_le _ _).trans (add_le_add ((Complex.abs_im_le_norm _).trans b) hv)⟩

end RegularDissection.Frame
