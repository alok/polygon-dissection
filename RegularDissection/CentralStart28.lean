import RegularDissection.CentralKernel28

open MeasureTheory Metric
open scoped Pointwise Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct

variable (G : Diagram) {W : Set ℂ}

theorem begin_round (fine : G.err ≤ G.s/104) {c : ℝ} (hc : 0 < c) (cap : c ≤ 1/6)
    (narrow : G.s ≤ c/500) (len : |‖G.z‖-0.575| ≤ G.s)
    (strip : ∀ j y, innerR c+G.s ≤ ‖y‖ → ‖y‖ ≤ outerR c-G.s → y ∈ G.S j)
    (far : ∀ j y, outerR c+G.s ≤ ‖y‖ → ‖y‖ ≤ 1-G.s → y ∈ G.B j)
    (meas : MeasurableSet W) (inside : ∀ u ∈ W, ‖u‖ ≤ ‖G.z‖)
    (n : ℕ) (hn : 0 < n) :
    ∃ K : Kernel G n W, K.w = 1.5*G.err*G.step^n := by
  obtain ⟨I,f,h⟩ := G.thin fine hc cap narrow len strip far n
  obtain ⟨E,w⟩ := divide (p:=Prod.snd) meas (fun u hu => h u (inside u hu))
  obtain ⟨hp,_,_,u⟩ := G.single_step fine
  have he : 0 ≤ G.err := by
    unfold Diagram.err
    have := G.ht
    positivity
  have pow : G.step^n ≤ 1/208 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ]
    exact (mul_le_of_le_one_left hp.le (pow_le_one₀ hp.le (by linarith))).trans u
  have ww : 1.5*G.err*G.step^n ≤ G.s/200 := by
    linarith only [mul_le_mul_of_nonneg_left pow he,fine,G.hs]
  exact ⟨⟨I,E,_,ww,f,w⟩,rfl⟩

theorem later_round (fine : G.err ≤ G.s/104) {c : ℝ} (hc : 0 < c) (cap : c ≤ 1/6)
    (narrow : G.s ≤ c/500) (len : |‖G.z‖-0.575| ≤ G.s)
    (strip : ∀ j y, innerR c+G.s ≤ ‖y‖ → ‖y‖ ≤ outerR c-G.s → y ∈ G.S j)
    (far : ∀ j y, outerR c+G.s ≤ ‖y‖ → ‖y‖ ≤ 1-G.s → y ∈ G.B j)
    (n : ℕ) (hn : 0 < n) :
    ∃ K : Kernel G n ((2:ℝ) • body G), K.w = 1.5*G.err*G.step^n ∧
      (∑ i ∈ K.paths, K.μ i) = 4 ∧
      ∀ j f, (∀ x, f x ≠ 0 → x ∈ body G) → Integrable f →
        Integrable (K.update j f) ∧ (∫ y, K.update j f y) = ∫ x, f x ∧
        (∫ y, |K.update j f y|) ≤ (∫ x, |f x|) ∧
        (∀ y, K.update j f y ≠ 0 → y ∈ body G) := by
  have bound (u) (hu : u ∈ (2:ℝ) • body G) : ‖u‖ ≤ ‖G.z‖ := by
    obtain ⟨x,hx,rfl⟩ := hu
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [fits G hx,(abs_le.mp len).1,narrow,cap]
  obtain ⟨K,e⟩ := begin_round G fine hc cap narrow len strip far
    (compact_scale (body_compact G) 2).measurableSet bound n hn
  exact ⟨K,e,budget K.parts (body_area G),fun j _ h =>
    K.step (fun x hx => second G (body_convex G) (body_symmetric G) (body_rot G) (h x hx) j)⟩

end RegularDissection.Frame.Central
