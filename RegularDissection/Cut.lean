import RegularDissection.Oblique
import RegularDissection.Trapezoid

/-! The half-rhombus and the two trapezoids partition the fundamental
triangle. Either vertical interval may meet the boundary. -/

noncomputable section
open Set Pentagon Filter

namespace RegularDissection
namespace Grid

theorem cut_bits {a b c d p q x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hd : 0 < d) (hdet : 0 < a*d - b*c) (hx : x = a*p + c*q) (hy : y = b*p + d*q)
    (hx' : x ≠ 3*(a+c)) (hq : q ≠ 0) :
    bit (0 ≤ x ∧ x < 3*a ∧ 0 ≤ y ∧ q ≤ 0) +
    bit (3*a ≤ x ∧ x < 3*a+3*c ∧ 0 ≤ y ∧ 3 ≤ p) +
    bit ((0 ≤ p ∧ p < 3 ∧ 0 ≤ q ∧ q < 3) ∧ q ≤ p) =
    bit (0 ≤ y ∧ x ≤ 3*(a+c) ∧ q ≤ p) := by
  have h₀ : q ≤ 0 → 0 ≤ y → 0 ≤ p := by
    intro h₁ h₂
    apply nonneg_of_mul_nonneg_right _ hb
    linarith [mul_nonpos_of_nonneg_of_nonpos hd.le h₁]
  have h₁ : q ≤ p → 0 ≤ y → 0 ≤ x := by
    intro h₁ h₂
    have hw : 0 ≤ p := by
      rcases le_total 0 q with h|h
      · exact h.trans h₁
      exact h₀ h h₂
    apply nonneg_of_mul_nonneg_left _ hd
    rw [show x*d = y*c + (a*d - b*c)*p by rw [hx,hy]; ring]
    exact add_nonneg (mul_nonneg h₂ hc) (mul_nonneg hdet.le hw)
  have h₂ : 3 ≤ p → 0 ≤ q → 3*a ≤ x := by
    intro h h'
    linarith [mul_le_mul_of_nonneg_left h ha.le, mul_nonneg hc h']
  have h₃ : p < 3 → q ≤ 0 → x < 3*a := by
    intro h h'
    linarith [mul_lt_mul_of_pos_left h ha, mul_nonpos_of_nonneg_of_nonpos hc h']
  have h₄ : 3 ≤ p → p ≤ q → 3*(a+c) ≤ x := by
    intro h h'
    linarith [mul_le_mul_of_nonneg_left h ha.le, mul_le_mul_of_nonneg_left (h.trans h') hc]
  have h₅ : p < 3 → q < 3 → x < 3*(a+c) := by
    intro h h'
    linarith [mul_lt_mul_of_pos_left h ha, mul_le_mul_of_nonneg_left h'.le hc]
  have h₆ : 0 ≤ p → 0 ≤ q → 0 ≤ y := by
    intro h h'
    rw [hy]
    exact add_nonneg (mul_nonneg hb.le h) (mul_nonneg hd.le h')
  rw [← mul_add]
  have hx₃ : 3*a ≤ 3*(a+c) := by linarith
  unfold bit
  split_ifs <;> grind

end Grid
end RegularDissection
