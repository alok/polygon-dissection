import RegularDissection.OscDecay28
import Mathlib.Topology.Algebra.InfiniteSum.Real

open MeasureTheory Finset
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} (R : Schedule G) {M C : ℝ}

def amount (M C : ℝ) :=
  ((40000/9801)*(2:ℝ)^R.start / volume.real (body G)) *
    (M * volume.real (R.region 0) + (80/3)*C)

/-- The geometric decay is faster than the doubling of path lengths. -/
theorem total (hm : 0 ≤ M) (hc : 0 ≤ C)
    {u : ℕ → ℝ} (nn : ∀ i, 0 ≤ u i)
    (cost : ∀ i, u i ≤ volume.real (R.region i) / volume.real (body G) *
      (4*(2:ℝ)^(R.start+i)*(10000/9801*ceiling G M C i))) :
    Summable u ∧ ∑' i, u i ≤ R.amount M C := by
  have hA := body_area G
  let a := (40000/9801)*(2:ℝ)^R.start / volume.real (body G)
  have ha : 0 ≤ a := by unfold a; positivity
  have b (i : ℕ) : ∑ l ∈ range i, u l ≤ R.amount M C := by
    cases i with
    | zero =>
      rw [range_zero,sum_empty,amount]
      have h : 0 ≤ volume.real (R.region 0) := measureReal_nonneg
      positivity
    | succ i =>
      have w : ∑ l ∈ range (i+1), u l ≤ a * ∑ l ∈ range (i+1),
          (2:ℝ)^l * ceiling G M C l * volume.real (R.region l) := by
        rw [mul_sum]
        refine sum_le_sum fun l _ => (cost l).trans (le_of_eq ?_)
        unfold a
        rw [pow_add]
        ring
      refine w.trans ?_
      rw [R.weighted,amount]
      exact mul_le_mul_of_nonneg_left (by
        linarith only [mul_nonneg hc (pow_nonneg (by norm_num : (0:ℝ) ≤ 0.7) i)]) ha
  exact ⟨summable_of_sum_range_le nn b,Real.tsum_le_of_sum_range_le nn b⟩

end RegularDissection.Frame.Central.Schedule
