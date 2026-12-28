import RegularDissection.DirectRadii28

noncomputable section
namespace RegularDissection.Frame.Direct

/-- Simultaneous legal paths for the two source components. There is no
test for whether the starting point belongs to the core or the annulus. -/
theorem narrow_paths {t c s : ℝ} {p q : ℕ} {z : ℂ}
    (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) (hs : 0 < s)
    (hc : 0 < c) (cap : c ≤ 1/6) (narrow : s ≤ c/500) (len : |‖z‖-0.575| ≤ s)
    (S B : ℤ → Set ℂ) (period : ∀ i j : ℤ, (p:ℤ) ∣ j-i → S j = S i)
    (disk : ∀ j y, ‖y‖ ≤ c-s → y ∈ S j)
    (strip : ∀ j y, innerR c+s ≤ ‖y‖ → ‖y‖ ≤ outerR c-s → y ∈ S j)
    (far : ∀ j y, outerR c+s ≤ ‖y‖ → ‖y‖ ≤ 1-s → y ∈ B j)
    (fine : ‖z‖*(2*(p*t)+q*t) ≤ s/104) :
    ∃ G : Diagram, G.p=p ∧ G.q=q ∧ G.t=t ∧ G.s=s ∧ G.z=z ∧ G.S=S ∧ G.B=B ∧
      outerR c+4*s ≤ ‖z‖ ∧
      ∀ n : ℕ, ∃ F : Finset (Script × ℂ),
        (∀ w ∈ F, w.1.size+1=2^(n+1) ∧ G.Usable w.1 w.2) ∧
        ∀ u : ℂ, ‖u‖ ≤ ‖z‖ → ∃ w ∈ F, ‖w.2-u‖ < s/50*(52*(G.err/s))^(n+1) := by
  obtain ⟨l,lt,tl,st,core,qr,tr,ml,mr,upper⟩ := margins hc cap hs narrow len
  have R : ∀ j y, |‖y‖-‖z‖| ≤ 3*s → y ∈ B j := by
    intro j y h
    exact far j y (by linarith only [(abs_le.mp h).1,qr]) (by linarith only [(abs_le.mp h).2,tr])
  let G : Diagram := ⟨p,q,t,s,‖z‖,z,S,B,hp,hq,ht,hs,st,
    by rw [sub_self,abs_zero];linarith,period,
    fun j y hy => disk j y (hy.trans core),R⟩
  refine ⟨G,rfl,rfl,rfl,rfl,rfl,rfl,rfl,qr,?_⟩
  intro n
  have init : ∀ u ∈ Metric.closedBall (0:ℂ) ‖z‖, G.Initial u := by
    intro u hu
    rw [Metric.mem_closedBall,dist_zero_right] at hu
    have a : ‖z‖*(2*(p*t)+q*t) ≤ s/100 := by linarith
    refine G.annular a l lt (hu.trans tl)
      (hu.trans (show ‖z‖ ≤ 2*‖z‖ by linarith)) ?_ ?_
    · intro j y hy
      change |‖y‖-midR c| ≤ 1.6*s at hy
      exact strip j y (by linarith only [(abs_le.mp hy).1,ml])
        (by linarith only [(abs_le.mp hy).2,mr])
    · intro j y h₀ h₁
      change ‖z‖-1.6*s ≤ ‖y‖ at h₀
      change ‖y‖ ≤ Real.sqrt (‖z‖^2+2*‖z‖*‖u‖)+1.6*s at h₁
      have h₂ : ‖z‖^2+2*‖z‖*‖u‖ ≤ 3*‖z‖^2 := by
        linarith only [mul_le_mul_of_nonneg_left hu (norm_nonneg z)]
      exact far j y (by linarith only [qr,h₀,hs])
        (by linarith only [h₁,Real.sqrt_le_sqrt h₂,upper])
  obtain ⟨F,ok,covers⟩ := G.finite_words fine n (isCompact_closedBall _ _) init
  exact ⟨F,ok,fun u h => covers u (by rwa [Metric.mem_closedBall,dist_zero_right])⟩

end RegularDissection.Frame.Direct
