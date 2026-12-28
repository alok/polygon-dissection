import RegularDissection.TinyNet28

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

/-- One intermediate radius works for the entire displacement disk.
There is no requirement on the number of source components. -/
theorem fixed_radius (fine : G.err ≤ G.s/104) {L D : ℝ}
    (l : 0 < L) (lt : L ≤ 2*‖G.z‖) (ld : D ≤ 2*L) (dt : D ≤ 2*‖G.z‖)
    (middle : ∀ j y, |‖y‖-L| ≤ 1.6*G.s → y ∈ G.S j)
    (outer : ∀ j y, ‖G.z‖-1.6*G.s ≤ ‖y‖ →
      ‖y‖ ≤ Real.sqrt (‖G.z‖^2+2*‖G.z‖*D)+1.6*G.s → y ∈ G.B j)
    (n : ℕ) :
    ∃ F : Finset (Script × ℂ),
      (∀ w ∈ F, w.1.size=2^n ∧ G.Usable w.1 w.2) ∧
      ∀ u : ℂ, ‖u‖ ≤ D → ∃ w ∈ F, ‖w.2-u‖ < 1.5*G.err*G.step^n := by
  have init : ∀ u ∈ Metric.closedBall (0:ℂ) D, G.Initial u := by
    intro u h
    rw [Metric.mem_closedBall,dist_zero_right] at h
    apply G.annular (by linarith [G.hs]) l lt (h.trans ld) (h.trans dt) middle
    intro j y yl yh
    exact outer j y yl (yh.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h (by positivity)))) le_rfl))
  obtain ⟨F,f,h⟩ := G.table fine n (isCompact_closedBall _ _) init
  exact ⟨F,f,fun u hu => h u (by rwa [Metric.mem_closedBall,dist_zero_right])⟩

theorem thin (fine : G.err ≤ G.s/104) {c : ℝ} (hc : 0 < c) (cap : c ≤ 1/6)
    (narrow : G.s ≤ c/500) (len : |‖G.z‖-0.575| ≤ G.s)
    (strip : ∀ j y, innerR c+G.s ≤ ‖y‖ → ‖y‖ ≤ outerR c-G.s → y ∈ G.S j)
    (far : ∀ j y, outerR c+G.s ≤ ‖y‖ → ‖y‖ ≤ 1-G.s → y ∈ G.B j)
    (n : ℕ) :
    ∃ F : Finset (Script × ℂ),
      (∀ w ∈ F, w.1.size=2^n ∧ G.Usable w.1 w.2) ∧
      ∀ u : ℂ, ‖u‖ ≤ ‖G.z‖ → ∃ w ∈ F, ‖w.2-u‖ < 1.5*G.err*G.step^n := by
  obtain ⟨l,lt,tl,_,_,qr,_,ml,mr,upper⟩ := margins hc cap G.hs narrow len
  refine G.fixed_radius fine l lt tl (by linarith [G.hs,G.len]) ?_ ?_ n
  · intro j y hy
    exact strip j y (by linarith only [(abs_le.mp hy).1,ml])
      (by linarith only [(abs_le.mp hy).2,mr])
  · intro j y h₀ h₁
    rw [show ‖G.z‖^2+2*‖G.z‖*‖G.z‖=3*‖G.z‖^2 by ring] at h₁
    exact far j y (by linarith only [qr,h₀,G.hs]) (h₁.trans upper)

theorem plain (fine : G.err ≤ G.s/104) {D : ℝ} (cover : D ≤ 1.02*‖G.z‖)
    (room : ∀ i y, ‖y‖ ≤ D/1.92 + 1.6*G.s → y ∈ G.S i) (n : ℕ) :
    ∃ F : Finset (Script × ℂ),
      (∀ w ∈ F, w.1.size=2^n ∧ G.Usable w.1 w.2) ∧
      ∀ u : ℂ, ‖u‖ ≤ D → ∃ w ∈ F, ‖w.2-u‖ < 1.5*G.err*G.step^n := by
  have init : ∀ u ∈ Metric.closedBall (0:ℂ) D, G.Initial u := by
    intro u h
    rw [Metric.mem_closedBall,dist_zero_right] at h
    apply G.core (by linarith [G.hs]) (h.trans cover)
    exact fun j y hy => room j y (hy.trans
      (add_le_add (div_le_div_of_nonneg_right h (by norm_num)) le_rfl))
  obtain ⟨F,f,h⟩ := G.table fine n (isCompact_closedBall _ _) init
  exact ⟨F,f,fun u hu => h u (by rwa [Metric.mem_closedBall,dist_zero_right])⟩

end RegularDissection.Frame.Direct.Diagram
