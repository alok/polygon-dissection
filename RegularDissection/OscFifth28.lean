import RegularDissection.OscSchedule28

open MeasureTheory
noncomputable section
namespace RegularDissection.Frame.Central
open Direct
variable {G : Diagram} {f : ℂ → ℝ} {d U : ℝ}

/-- The initial modulus is tested at small radii only. The fifth power
    avoids a choice of real power notation at the origin. -/
def fifth (d U : ℝ) (f : ℂ → ℝ) :=
  ∀ r : ℝ, 0 < r → r ≤ d → (∫ x, osc r f x)^5 * d ≤ U^5*r

theorem decay_fifth (hd : 0 < d) (hu : 0 ≤ U)
    (hg : 0 < G.step) (hf : G.step ≤ 0.35^5) (a : fifth d U f) (i : ℕ) :
    (∫ x, osc (d*G.step^i) f x) ≤ U*0.35^i := by
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
  apply (mul_le_mul_iff_of_pos_right hd).mp
  have b := a (d*G.step^i) (by positivity)
    (mul_le_of_le_one_right hd.le (pow_le_one₀ hg.le (by linarith)))
  refine b.trans ?_
  rw [mul_pow,← pow_mul,mul_comm i, pow_mul, ← mul_assoc (U^5) d, mul_right_comm (U^5) d]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hf _) (by positivity)) hd.le

theorem radius_ratio (hd : 0 < d) (hg : 0 < G.step) (hf : G.step ≤ 0.35^5) (i : ℕ) :
    0 < d*G.step^i ∧ d*G.step^i/G.s ≤ d/G.s * 0.35^i := by
  have s := G.hs
  rw [div_mul_eq_mul_div]
  exact ⟨by positivity,div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hg.le (by linarith) i) hd.le) s.le⟩

end RegularDissection.Frame.Central
