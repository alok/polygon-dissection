import RegularDissection.PairWalk28
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace RegularDissection.Frame

/-- Cancellation by the common multiplier. Only its distance from 1 is used. -/
theorem rotated_pairs28 {S : ℝ} {R : ℂ} {n : ℕ} (w : ℕ → ℂ)
    (hr : ‖1-R‖ ≤ 0.000404) (hu : ∀ i < n, ‖w (2*i)‖ ≤ 0.501*S)
    (hw : ∀ i < n, w (2*i+1) = -(R*w (2*i))) (i : ℕ) (hi : i < n) :
    ‖w (2*i)+w (2*i+1)‖ ≤ 0.501*0.000404*S := by
  rw [hw i hi,show w (2*i) + -(R*w (2*i)) = (1-R)*w (2*i) by ring,norm_mul]
  exact (mul_le_mul hr (hu i hi) (norm_nonneg _) (by norm_num)).trans (by linarith)

theorem six_pairs28 {S V : ℝ} (w : ℕ → ℂ) (hs : 0 ≤ S)
    (he : ∀ i < 6, ‖w (2*i)+w (2*i+1)‖ ≤ 0.501*0.000404*S)
    (hu : ∀ i ≤ 6, ‖w (2*i)‖ ≤ 0.501*S)
    (hv : ∀ i ≤ 6, |(w (2*i)).im| ≤ V*S) (k : ℕ) (hk : k ≤ 13) :
    ‖travel28 w k‖ ≤ (if k%2=0 then 0.001214424 else 0.502214424)*S ∧
    |(travel28 w k).im| ≤ (if k%2=0 then 0.001214424 else 0.001214424+V)*S := by
  have hj : k/2 ≤ 6 := by omega
  have ht : ((k/2:ℕ):ℝ) ≤ 6 := by exact_mod_cast hj
  have b := mul_le_mul_of_nonneg_right ht hs
  obtain ⟨a,d,f⟩ := pair_prefix28 w he hj (hu _ hj) (hv _ hj)
  split
  · rw [show 2*(k/2) = k by omega] at a
    exact ⟨by linarith only [a,b],(Complex.abs_im_le_norm _).trans (by linarith only [a,b])⟩
  · rw [show 2*(k/2)+1 = k by omega] at d f
    constructor <;> linarith only [d,f,b]

theorem thirteen28 {S : ℝ} (w : ℕ → ℂ) (hs : 0 ≤ S)
    (he : ∀ i < 6, ‖w (2*i)+w (2*i+1)‖ ≤ 0.501*0.000404*S)
    (hu : ∀ i ≤ 6, ‖w (2*i)‖ ≤ 0.501*S)
    (hv : ∀ i ≤ 6, |(w (2*i)).im| ≤ 0.501*0.242*S) (k : ℕ) (hk : k ≤ 13) :
    ‖travel28 w k‖ ≤ (if k%2=0 then 0.00122 else 0.50222)*S ∧
    |(travel28 w k).im| ≤ 0.123*S := by
  obtain ⟨a,b⟩ := six_pairs28 w hs he hu hv k hk
  split_ifs at * <;> constructor <;> linarith only [a,b,hs]

/-- The effect of the two pairs for one axis at the quadratic order,
    together with its linear pair. Their order can change. -/
theorem two_orders28 (R u v : ℂ) :
    (u - R*u) + (v - R*v) + (-R*v + R^2*v) =
    (1-R)*u + (1-R)^2*v := by ring

end RegularDissection.Frame
