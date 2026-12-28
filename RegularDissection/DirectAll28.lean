import RegularDissection.DirectDigit28
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram

variable (G : Diagram)

theorem correct {δ : ℂ} (nz : δ ≠ 0) {v u a w : ℂ}
    (hw : w = (u-v)/δ) : v+δ*a-u = δ*(a-w) := by
  rw [hw,mul_sub,mul_div_cancel₀ _ nz]
  ring

/-- The tolerance on the ideal endpoint includes a buffer. Thus it
also covers every walk selected by its *realized* endpoint in the s-disk. -/
theorem series {d : ℤ} (shift : (G.p:ℤ) ∣ d) (pos : 0 < ‖G.diff d‖)
    (h : ‖G.diff d‖ ≤ 1/2) (small : G.err ≤ G.s/50 * ‖G.diff d‖)
    {u : ℂ} (init : G.Initial u) (n : ℕ) :
    ∃ (P : Script) (v : ℂ), P.size+1 = 2^(n+1) ∧ ‖v-u‖ ≤ G.s/50 * ‖G.diff d‖^(n+1) ∧
      ∀ i j : ℤ, (G.p:ℤ) ∣ j-i → ∀ x ∈ G.S i, ‖x+G.rot j u‖ ≤ 1.1*G.s →
        G.Runs i P j x (x+G.rot j v) := by
  induction n with
  | zero =>
    obtain ⟨P,v,sz,ev,ok⟩ := init
    refine ⟨P,v,by rw [sz]; rfl,by simpa using ev.trans small,?_⟩
    exact fun i j c x hx b' => ok i j c x hx (by linarith [G.hs])
  | succ n ih =>
    obtain ⟨P,v,sz,ev,ok⟩ := ih
    let δ := (G.diff d)^(n+1)
    have hn : 0 < ‖δ‖ := by unfold δ; rw [norm_pow]; exact pow_pos pos _
    let w := (u-v)/δ
    have hw : ‖w‖ ≤ G.s/50 := by
      rw [show w = (u-v)/δ from rfl,norm_div,div_le_iff₀ hn,norm_sub_rev]
      unfold δ
      rw [norm_pow]; exact ev
    obtain ⟨Q,a,sq,ea,go⟩ := G.digit shift h small (n+1) hw
    refine ⟨.thenDo P Q,v+δ*a,?_,?_,?_⟩
    · rw [Script.size,sq,show (2:ℕ)^(n+1+1)=2^(n+1)*2 from pow_succ _ _]
      omega
    · rw [correct (norm_pos_iff.mp hn) (show w=(u-v)/δ from rfl),norm_mul]
      unfold δ
      rw [norm_pow,show ‖G.diff d‖^(n+1+1)=‖G.diff d‖^(n+1)*‖G.diff d‖ from pow_succ _ _]
      exact (mul_le_mul_of_nonneg_left (ea.trans small) (pow_nonneg pos.le _)).trans_eq
        (by ring)
    intro i j c x hx b
    have bound : ‖v-u‖ ≤ G.s/50 := ev.trans (mul_le_of_le_one_right
      (by linarith [G.hs]) (pow_le_one₀ pos.le (by linarith)))
    have near : ‖x+G.rot j v‖ ≤ 1.2*G.s := by
      have t := norm_add_le (x+G.rot j u) (G.rot j (v-u))
      rw [G.rot_norm,G.rot_sub,show x+G.rot j u+(G.rot j v-G.rot j u) = x+G.rot j v by abel] at t
      linarith only [bound,t,b,G.hs]
    rw [Runs,rot_add,← add_assoc]
    exact ⟨_,ok i j c x hx b,go i j c _ near⟩

end RegularDissection.Frame.Direct.Diagram
