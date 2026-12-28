import RegularDissection.OscWidth28

open Metric MeasureTheory
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct
variable {f : ℂ → ℝ} {c s M T d : ℝ}

theorem supported_osc (bound : ∀ x, |f x| ≤ M)
    (support : ∀ x, f x ≠ 0 → ‖x‖ ≤ T) (hd : 0 < d) :
    Integrable (osc d f) := by
  obtain ⟨a,_⟩ := chi_integrable (B:=closedBall (0:ℂ) (T+d))
    measurableSet_closedBall (isCompact_closedBall _ _).measure_lt_top.ne
  refine (a.const_mul (2*M)).mono' (osc_measurable hd bound).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (osc_nonneg hd bound x)]
  apply spread_le (nonempty_ball.mpr hd)
  intro y hy z hz
  by_cases k : x ∈ closedBall (0:ℂ) (T+d)
  · rw [chi,ite_eq_left k,mul_one]
    linarith only [(abs_le.mp (bound y)).2,(abs_le.mp (bound z)).1]
  have vanish (u : ℂ) (h : u ∈ ball x d) : f u = 0 := by
    by_contra b
    apply k
    rw [mem_closedBall,dist_zero_right]
    have m : ‖x-u‖ < d := by rw [← dist_eq_norm,dist_comm]; exact h
    linarith only [m,support u b,(abs_le.mp (abs_norm_sub_norm_le x u)).2]
  rw [chi,ite_eq_right k,mul_zero,vanish y hy,vanish z hz,sub_zero]

def near_source (c s : ℝ) (f : ℂ → ℝ) :=
  ∀ x, f x ≠ 0 → ‖x‖ ≤ c+s ∨ innerR c-s ≤ ‖x‖ ∧ ‖x‖ ≤ outerR c+s

theorem initial (hs : 0 < s) (h : near_source c s f) :
    ∀ x, f x ≠ 0 → x ∈ firstRegion c s := by
  intro x hx
  apply in_first.mpr
  rcases h x hx with a|⟨b,d⟩
  · left; linarith
  · right; constructor <;> linarith

theorem initial_mass (hs : 0 < s) (h : near_source c s f)
    (bound : ∀ x, |f x| ≤ M) (hf : Integrable f) :
    (∫ x, |f x|) ≤ M * volume.real (firstRegion c s) := by
  have s0 := initial hs h
  have e : (∫ x in firstRegion c s, |f x|) = ∫ x, |f x| :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      by rw [show f x = 0 from Classical.byContradiction fun n => hx (s0 _ n),abs_zero]
  have sub : firstRegion c s ⊆ closedBall 0 (c+2*s) ∪ closedBall 0 (outerR c+2*s) :=
    Set.union_subset_union (Set.Subset.refl _) Set.sdiff_subset
  have fin : volume (firstRegion c s) ≠ ⊤ := ((measure_mono sub).trans_lt
    ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).measure_lt_top).ne
  rw [← e,mul_comm,← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on hf.abs.integrableOn (integrableOn_const fin)
    (first_measurable _ _) (fun x _ => bound x)

end RegularDissection.Frame.Central
