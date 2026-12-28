import RegularDissection.StrictFlow28
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Metric Filter
open scoped Topology
noncomputable section
namespace RegularDissection.Frame.Central
variable {f : ℂ → ℝ} {M T : ℝ}

theorem osc_continuity (bound : ∀ x, |f x| ≤ M) {x : ℂ} (h : ContinuousAt f x) :
    Tendsto (fun n : ℕ => osc ((1/2:ℝ)^n) f x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨δ,hd,u⟩ := Metric.continuousAt_iff.mp h (ε/3) (by positivity)
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [g.eventually (gt_mem_nhds hd)] with n hn
  have p : 0 < (1/2:ℝ)^n := by positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (osc_nonneg p bound x)]
  apply lt_of_le_of_lt _ (show 2*(ε/3) < ε by linarith)
  apply spread_le (nonempty_ball.mpr p)
  intro y hy z hz
  have a := u ((mem_ball.mp hy).trans hn)
  have b := u ((mem_ball.mp hz).trans hn)
  rw [Real.dist_eq,abs_lt] at a b
  linarith only [a.2,b.1]

/-- A bounded a.e. continuous function of bounded support can be
    averaged with any sufficiently fine mesh, even at its jumps. -/
theorem AlmostContinuous.osc_limit (h : AlmostContinuous f)
    (bound : ∀ x, |f x| ≤ M) (supp : ∀ x, f x ≠ 0 → ‖x‖ ≤ T) :
    Tendsto (fun n : ℕ => ∫ x, osc ((1/2:ℝ)^n) f x) atTop (𝓝 0) := by
  have p (n : ℕ) : 0 < (1/2:ℝ)^n := by positivity
  have dom (n : ℕ) : ∀ᵐ x, ‖osc ((1/2:ℝ)^n) f x‖ ≤ osc 1 f x := by
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (osc_nonneg (p n) bound x)]
    have sub : ball x ((1/2:ℝ)^n) ⊆ ball x 1 :=
      ball_subset_ball (pow_le_one₀ (by norm_num) (by norm_num))
    exact spread_le (nonempty_ball.mpr (p n)) (fun _ hy _ hz => gap bound (sub hy) (sub hz))
  have c := tendsto_integral_of_dominated_convergence (F:=fun n x => osc ((1/2:ℝ)^n) f x)
    (f:=fun _ => 0) (osc 1 f)
    (fun n => (osc_measurable (p n) bound).aestronglyMeasurable)
    (supported_osc bound supp (by norm_num)) dom (h.mono fun _ t => osc_continuity bound t)
  simpa only [integral_zero] using c

end RegularDissection.Frame.Central
