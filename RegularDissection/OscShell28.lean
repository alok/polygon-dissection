import RegularDissection.OscGate28

open MeasureTheory Metric
open scoped Pointwise Classical
noncomputable section
namespace RegularDissection.Frame.Central

variable {B : Set ℂ} {r t d : ℝ}

theorem chi_integrable (hb : MeasurableSet B) (h : volume B ≠ ⊤) :
    Integrable (chi B) ∧ (∫ x, chi B x) = volume.real B := by
  have e : chi B = B.indicator (fun _ => (1:ℝ)) := rfl
  rw [e]
  exact ⟨(integrable_indicator_iff hb).mpr (integrableOn_const h),
    integral_indicator_one hb⟩

theorem shell (conv : Convex ℝ B) (hb : closedBall 0 r ⊆ B)
    (ht : 0 < t) (lt : t ≤ 1) (hd : 0 < d) (small : d ≤ t*r) (x : ℂ) :
    osc d (chi B) x ≤ chi (((1+t) • B) \ ((1-t) • B)) x := by
  apply spread_le (nonempty_ball.mpr hd)
  intro y hy z hz
  have nn : 0 ≤ chi (((1+t) • B) \ ((1-t) • B)) x := by
    unfold chi
    split <;> norm_num
  by_cases a : y ∈ B
  · by_cases b : z ∈ B
    · simpa only [chi,ite_eq_left a,ite_eq_left b,sub_self] using nn
    have out : x ∈ (1+t) • B := by
      have e : ‖x-y‖ ≤ t*r := by
        rw [← dist_eq_norm,dist_comm]
        exact (mem_ball.mp hy).le.trans small
      simpa using outside conv hb ht a e
    have inn : x ∉ (1-t) • B := by
      intro hx
      have e : ‖z-x‖ ≤ t*r := by
        rw [← dist_eq_norm]
        exact (mem_ball.mp hz).le.trans small
      exact b (by simpa using inside conv hb ht lt hx e)
    have c : x ∈ ((1+t) • B) \ ((1-t) • B) := ⟨out,inn⟩
    rw [chi,chi,chi,ite_eq_left a,ite_eq_right b,ite_eq_left c,sub_zero]
  · refine le_trans ?_ nn
    rw [chi,ite_eq_right a,chi]
    split <;> norm_num

end RegularDissection.Frame.Central
