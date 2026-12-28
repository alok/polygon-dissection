import RegularDissection.StrictEdge28

noncomputable section
open MeasureTheory Finset
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m : ℕ} {R : Schedule G} {f : Fin m → ℂ → ℝ} {P : ℝ}

/-- Keep the same finite index set on every edge. Compare both signs
    with the unused part of the positive series. -/
theorem unused {v u : ℕ → ℝ} (sv : Summable v) (su : Summable u)
    (maj : ∀ i, |u i| ≤ v i) (s : Finset ℕ) :
    |(∑' i, u i) - ∑ i ∈ s, u i| ≤ (∑' i, v i) - ∑ i ∈ s, v i := by
  have a := (sv.add su).sum_le_tsum s (fun i _ => by
    change 0 ≤ v i + u i
    linarith only [(abs_le.mp (maj i)).1])
  have b := (sv.sub su).sum_le_tsum s (fun i _ => by
    change 0 ≤ v i - u i
    linarith only [(abs_le.mp (maj i)).2])
  simp only [sum_add_distrib,sum_sub_distrib,
    sv.tsum_add su,sv.tsum_sub su] at a b
  apply abs_le.mpr
  constructor <;> linarith only [a,b]

def allowance (R : Schedule G) (M C : ℝ) (i : ℕ) :=
  volume.real (R.region i) / volume.real (body G) *
    (4*(2:ℝ)^(R.start+i)*(10000/9801*ceiling G M C i))

theorem Routed.envelope (h : R.Routed f P) :
    ∃ M C, Summable (R.allowance M C) ∧ ∑' i, R.allowance M C i ≤ R.amount M C ∧
      ∀ a b i, |R.row f (hit m a b) i| ≤ R.allowance M C i := by
  obtain ⟨M,C,lim⟩ := h.bound
  have top (j) (i : ℕ) (x) :
      |R.state (Fin.val j) (f j) i x| ≤ ceiling G |M| |C| i := by
    refine (lim j i x).trans ?_
    cases i with
    | zero => exact le_abs_self _
    | succ i =>
      apply div_le_div_of_nonneg_right _ (body_area G).le
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have nn (i) : 0 ≤ R.allowance |M| |C| i := by
    have v : 0 ≤ volume.real (R.region i) := measureReal_nonneg
    have t := body_area G
    have w := ceiling_nonneg (G:=G) (abs_nonneg M) (abs_nonneg C) i
    unfold allowance
    positivity
  obtain ⟨sv,hv⟩ := R.total (abs_nonneg M) (abs_nonneg C) nn (fun _ => le_rfl)
  refine ⟨|M|,|C|,sv,hv,?_⟩
  intro a b i
  exact (h.major a b i).trans ((R.K i).price
    (f:=fun j : Fin m => R.state j.val (f j) i)
    (fun j => R.covered (h.available j) i)
    (ceiling_nonneg (abs_nonneg M) (abs_nonneg C) i) (fun j => top j i) a b)

end RegularDissection.Frame.Central.Schedule
