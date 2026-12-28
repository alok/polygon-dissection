import RegularDissection.DirectCore28
import RegularDissection.DirectPower28

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram

variable (G : Diagram)

theorem scaled {d : ℤ} (h : ‖G.diff d‖ ≤ 1/2)
    (small : G.err ≤ G.s/50 * ‖G.diff d‖) : G.err ≤ G.s/100 := by
  linarith only [small,mul_le_mul_of_nonneg_left h (show 0 ≤ G.s/50 by linarith [G.hs])]

/-- A correction at level n is valid with its *actual* starting point
anywhere in the disk of radius 6s/5, with no test on the other endpoint. -/
theorem digit {d : ℤ} (shift : (G.p:ℤ) ∣ d) (h : ‖G.diff d‖ ≤ 1/2)
    (small : G.err ≤ G.s/50 * ‖G.diff d‖) (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ G.s/50) :
    ∃ (Q : Script) (v : ℂ), Q.size = 2^n ∧ ‖v-w‖ ≤ G.err ∧
      ∀ i j : ℤ, (G.p:ℤ) ∣ j-i → ∀ x : ℂ, ‖x‖ ≤ 1.2*G.s →
        G.Runs i Q j x (x+G.rot j ((G.diff d)^n*v)) := by
  have he := G.scaled h small
  obtain ⟨P,v,sz,ev,ok⟩ := G.micro he hw
  have hv : ‖v‖ ≤ 0.03*G.s := by
    have k := norm_add_le (v-w) w
    rw [sub_add_cancel] at k
    linarith
  have run : G.InteriorRun P v 0 := by
    intro i j h₀ x hx _
    exact ok i j h₀ x (G.disk i x (by linarith [G.hs])) (by
      linarith only [norm_add_le x (G.rot j w),G.rot_norm j w,hx,hw,G.hs])
  obtain ⟨Q,qsz,body⟩ := G.power run shift h n
  refine ⟨Q,v,by rw [qsz,sz,mul_one],ev,?_⟩
  intro i j h₀ x hx
  have ha : ‖(G.diff d)^n*v‖ ≤ ‖v‖ := by
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (h.trans (by norm_num)))
  have hr : 2*(1-‖G.diff d‖^n)*‖v‖ ≤ 2*‖v‖ := by
    linarith only [mul_nonneg (pow_nonneg (norm_nonneg (G.diff d)) n) (norm_nonneg v)]
  apply body i j h₀ x
  · linarith [G.hs]
  · linarith only [norm_add_le x (G.rot j ((G.diff d)^n*v)),
      G.rot_norm j ((G.diff d)^n*v),ha,hv,hx,hr,G.hs]

end RegularDissection.Frame.Direct.Diagram
