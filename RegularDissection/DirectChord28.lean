import RegularDissection.DirectAll28

noncomputable section
namespace RegularDissection.Frame.Direct

/-- Squaring the ideal direction in the four-edge construction gives
a chord of *exactly* the requested length. Round that direction once. -/
theorem chord {b h : ℝ} (h₀ : 0 < h) (b₀ : 0 ≤ b) (b₁ : b ≤ 1.02) :
    ∃ j : ℤ, |‖1-dir h j‖-b| ≤ h/2 := by
  have B : ‖(b:ℂ)‖ = b := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg b₀]
  obtain ⟨A,V,hA,hV,_,e⟩ := ideal (le_refl 1) (B.le.trans b₁)
  have R : ‖1-V^2‖ = b := by
    have E : A*(1-V^2) = (b:ℂ) := by rw [← e]; unfold offset; ring
    rw [← B,← E,norm_mul,hA,one_mul]
  obtain ⟨j,hj⟩ := round 1 (V^2) (by rw [norm_pow,hV,one_pow,norm_one]) h₀
  rw [one_mul,norm_one,one_mul] at hj
  refine ⟨j,?_⟩
  rw [← R]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [show 1-dir h j-(1-V^2)=V^2-dir h j by ring,norm_sub_rev]
  exact hj

namespace Diagram
variable (G : Diagram)

theorem mesh : 0 < (G.p:ℝ)*G.t ∧ 2*((G.p:ℝ)*G.t) ≤ G.err/G.s := by
  have hp := mul_pos (Nat.cast_pos.mpr G.hp) G.ht
  have hq := mul_pos (Nat.cast_pos.mpr G.hq) G.ht
  refine ⟨hp,?_⟩
  apply (le_div_iff₀ G.hs).mpr
  unfold err
  linarith only [mul_le_mul_of_nonneg_right G.len hp.le,mul_nonneg (norm_nonneg G.z) hq.le]

theorem shrink (fine : G.err ≤ G.s/104) :
    ∃ d : ℤ, (G.p:ℤ) ∣ d ∧ 0 < ‖G.diff d‖ ∧ ‖G.diff d‖ ≤ 1/2 ∧
      G.err ≤ G.s/50 * ‖G.diff d‖ ∧ ‖G.diff d‖ < 52*(G.err/G.s) := by
  obtain ⟨hp,he⟩ := G.mesh
  have hp' : 0 < G.err/G.s := by linarith
  have hc : G.err/G.s ≤ 1/104 := (div_le_iff₀ G.hs).mpr (by linarith)
  obtain ⟨j,hj⟩ := chord hp (show 0 ≤ 51*(G.err/G.s) by positivity) (by linarith)
  have hdir : dir G.t (G.p*j) = dir (G.p*G.t) j := by
    simpa [dir,turn] using translate G.t 0 G.p j
  rw [← hdir] at hj
  have h := abs_le.mp hj
  refine ⟨G.p*j,dvd_mul_right _ _,?_⟩
  unfold diff
  refine ⟨by linarith [h.1],by linarith [h.2],?_,by linarith [h.2]⟩
  have r : G.err/G.s ≤ ‖1-dir G.t (G.p*j)‖/50 := by linarith [h.1]
  linarith only [(div_le_iff₀ G.hs).mp r]

end Diagram
end RegularDissection.Frame.Direct
