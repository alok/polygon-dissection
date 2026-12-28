import RegularDissection.OscRegion28

open MeasureTheory Metric
open scoped Pointwise
noncomputable section
namespace RegularDissection.Frame.Central
open Direct

variable (G : Diagram)

theorem plan (fine : G.err ≤ G.s/104) {c : ℝ} (hc : 0 < c) (cap : c ≤ 1/6)
    (narrow : G.s ≤ c/500) (len : |‖G.z‖-0.575| ≤ G.s)
    (strip : ∀ j y, innerR c+G.s ≤ ‖y‖ → ‖y‖ ≤ outerR c-G.s → y ∈ G.S j)
    (far : ∀ j y, outerR c+G.s ≤ ‖y‖ → ‖y‖ ≤ 1-G.s → y ∈ G.B j)
    (n : ℕ) (hn : 0 < n) :
    ∃ R : Schedule G, R.start = n ∧ R.region 0 = firstRegion c G.s ∧
      ∀ i, (R.K i).w = 1.5*G.err*G.step^(n+i) := by
  let W := fun i : ℕ => if i = 0 then firstRegion c G.s else (2:ℝ) • body G
  have later (i : ℕ) : W (i+1) = (2:ℝ) • body G := by simp [W]
  have usable (i : ℕ) : MeasurableSet (W i) ∧ ∀ u ∈ W i, ‖u‖ ≤ ‖G.z‖ := by
    cases i with
    | zero => exact ⟨first_measurable _ _,first_radius G hc cap narrow len⟩
    | succ i =>
      rw [later]
      refine ⟨(compact_scale (body_compact G) 2).measurableSet,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [fits G hx,(abs_le.mp len).1,narrow,cap]
  choose K hk using fun i => begin_round G fine hc cap narrow len strip far
    (usable i).1 (usable i).2 (n+i) (by omega)
  exact ⟨⟨n,W,K,later⟩,rfl,rfl,hk⟩

theorem accuracy (fine : G.err ≤ G.s/104) {n : ℕ} (hn : 0 < n) :
    let d := 1.5*G.err*G.step^n
    0 < d ∧ d/G.s ≤ 0.00007 ∧ G.step ≤ 0.35^5 := by
  obtain ⟨a,_,_,b⟩ := G.single_step fine
  have s := G.hs
  have p : 0 < G.err := by
    have z := G.hs.trans_le G.len
    have t := G.ht
    have h := G.hp
    unfold Diagram.err
    positivity
  have e : G.step^n ≤ 1/208 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ]
    exact (mul_le_of_le_one_left a.le (pow_le_one₀ a.le (by linarith))).trans b
  refine ⟨by positivity,(div_le_iff₀ s).mpr ?_,by linarith only [b]⟩
  linarith only [mul_le_mul_of_nonneg_left e p.le,fine,s]

end RegularDissection.Frame.Central
