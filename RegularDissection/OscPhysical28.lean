import RegularDissection.OscFifth28
import RegularDissection.OscFormula28

open MeasureTheory
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m : ℕ} (R : Schedule G)
  {c : ℝ} {d M U : ℝ} {f : Fin m → ℂ → ℝ}

/-- The actual first region has area O(c), not O(1). There is no a
    priori L¹ bound, later support hypothesis, or later regularity input. -/
theorem physical (hc : 0 < c) (cap : c ≤ 1/6) (narrow : G.s ≤ c/500)
    (len : |‖G.z‖-0.575| ≤ G.s)
    (first : R.region 0 = firstRegion c G.s)
    (hd : 0 < d) (small : d/G.s ≤ 0.00007)
    (hp : 0 < G.step) (hs : G.step ≤ 0.35^5)
    (rad : ∀ i, (R.K i).w = d*G.step^i)
    (support : ∀ j, near_source c G.s (f j))
    (hm : 0 ≤ M) (hu : 0 ≤ U) (bound : ∀ j x, |f j x| ≤ M)
    (hf : ∀ j, Integrable (f j)) (zero : ∀ j, (∫ x, f j x) = 0)
    (oscill : ∀ j, fifth d U (f j)) :
    (∃ C : ℝ, ∀ j : Fin m, ∀ i x, |R.state j.val (f j) i x| ≤ ceiling G M C i) ∧
    ∀ a : ℤ, ∀ b : ℂ,
    Summable (R.cost f a b) ∧ ∑' i, R.cost f a b i ≤
      (2:ℝ)^R.start / volume.real (body G) * (4.3*M*c*area 1 + 113*U) := by
  have av (j : Fin m) : Kernel.available G (R.region 0) j.val (f j) := by
    rw [first]
    exact first_cover G (support j)
  have l1 (j : Fin m) : (∫ x, |f j x|) ≤ R.base M := by
    rw [base,first]
    exact initial_mass G.hs (support j) (bound j) (hf j)
  have hz (j : Fin m) (i : ℕ) : Integrable (osc (R.K i).w (f j)) ∧
      (∫ x, osc (R.K i).w (f j) x) ≤ U * 0.35^i := by
    rw [rad]
    refine ⟨supported_osc (bound j) (T:=‖G.z‖) ?_ (by positivity),
      decay_fifth hd hu hp hs (oscill j) i⟩
    intro x hx
    exact first_radius G hc cap narrow len _ (initial G.hs (support j) x hx)
  have hv : 0 ≤ R.budget M U (R.base M) (d/G.s) := by
    have ht := G.hs
    have hb : 0 ≤ volume.real (R.region 0) := measureReal_nonneg
    unfold budget base
    positivity
  have radius (i : ℕ) : 0 < (R.K i).w ∧ (R.K i).w/G.s ≤ d/G.s*0.35^i := by
    rw [rad]
    exact radius_ratio hd hp hs i
  refine ⟨⟨_,fun j => R.decay (av j) (bound j) (hf j) (zero j) (l1 j)
    small radius (hz j) hv le_rfl⟩,?_⟩
  intro a b
  obtain ⟨su,price⟩ := R.price av hm bound hf zero l1 small
    radius hz hv le_rfl a b
  exact ⟨su,price.trans (R.explicit hm hu small first hc cap narrow)⟩

end RegularDissection.Frame.Central.Schedule
