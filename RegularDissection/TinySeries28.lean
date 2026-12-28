import RegularDissection.TinyPower28
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

/-- The bound that permits the next digit and the error finally
charged to the integral are different. The latter is twice as sharp. -/
theorem tiny_series (fine : G.err ≤ G.s/104) {r : ℤ}
    (l : 0 < ‖G.width r‖) (big : G.err ≤ 2*‖G.width r‖)
    (small : 2*‖G.width r‖ < 3*G.err) {u : ℂ} (init : G.Initial u) (n : ℕ) :
    ∃ (P : Script) (v : ℂ), P.size = 2^n ∧ ‖v-u‖ ≤ 2*‖G.width r‖*‖G.diff G.p‖^n ∧
      ‖v-u‖ < 1.5*G.err*G.step^n ∧
      ∀ i j : ℤ, (G.p:ℤ) ∣ j-i → ∀ x ∈ G.S i, ‖x+G.rot j u‖ ≤ 1.1*G.s →
        G.Runs i P j x (x+G.rot j v) := by
  obtain ⟨hs,low,high,h⟩ := G.single_step fine
  have pos : 0 < ‖G.diff G.p‖ := by linarith
  induction n with
  | zero =>
    obtain ⟨P,v,sz,ev,ok⟩ := init
    refine ⟨P,v,sz,by rw [pow_zero,mul_one];exact ev.trans big,
      by rw [pow_zero,mul_one];linarith,?_⟩
    exact fun i j c x hx b => ok i j c x hx (by linarith [G.hs])
  | succ n ih =>
    obtain ⟨P,v,sz,ev,_,ok⟩ := ih
    let δ := (G.diff G.p)^n
    have hn : 0 < ‖δ‖ := by unfold δ;rw [norm_pow];exact pow_pos pos _
    let w := (u-v)/δ
    have hw : ‖w‖ ≤ 2*‖G.width r‖ := by
      rw [show w=(u-v)/δ from rfl,norm_div,div_le_iff₀ hn,norm_sub_rev u v]
      unfold δ
      rw [norm_pow];exact ev
    obtain ⟨Q,a,sq,ea,go⟩ := G.lift_tiny fine l small n hw
    have error : ‖v+δ*a-u‖ ≤ ‖G.diff G.p‖^n*(‖G.width r‖*G.step) := by
      rw [correct (norm_pos_iff.mp hn) (show w=(u-v)/δ from rfl),norm_mul]
      unfold δ
      rw [norm_pow]
      exact mul_le_mul_of_nonneg_left ea (pow_nonneg pos.le _)
    refine ⟨.thenDo P Q,v+δ*a,?_,?_,?_,?_⟩
    · rw [Script.size,sq,sz,pow_succ];omega
    · apply error.trans
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_left low
        (mul_nonneg (pow_nonneg pos.le n) l.le)]
    · have a₀ : ‖G.width r‖ < 1.5*G.err := by linarith only [small]
      have k := mul_lt_mul_of_pos_right a₀ (pow_pos hs (n+1))
      apply error.trans_lt
      apply lt_of_le_of_lt _ k
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le high n)
        (mul_nonneg l.le hs.le)).trans_eq (by ring)
    intro i j c x hx b
    have bound := ev.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ pos.le (by linarith)))
    have near : ‖x+G.rot j v‖ ≤ 1.2*G.s := by
      have t := norm_add_le (x+G.rot j u) (G.rot j (v-u))
      rw [G.rot_norm,G.rot_sub,show x+G.rot j u+(G.rot j v-G.rot j u) = x+G.rot j v by abel] at t
      linarith only [bound,t,b,G.hs,small,fine]
    rw [Runs,rot_add,← add_assoc]
    exact ⟨_,ok i j c x hx b,go i j c _ near⟩

end RegularDissection.Frame.Direct.Diagram
