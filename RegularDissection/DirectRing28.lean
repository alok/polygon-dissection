import RegularDissection.DirectMiddle28
import RegularDissection.DirectChord28

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

/-- For a source in a thin annulus, the first return may be required
to stay in that annulus. All further corrections use only the 2s-disk. -/
theorem annular (fine : G.err ≤ G.s/100) {L : ℝ} {u : ℂ}
    (l : 0 < L) (lt : L ≤ 2*‖G.z‖) (lu : ‖u‖ ≤ 2*L)
    (short : ‖u‖ ≤ 2*‖G.z‖)
    (middle : ∀ j y, |‖y‖-L| ≤ 1.6*G.s → y ∈ G.S j)
    (outer : ∀ j y, ‖G.z‖-1.6*G.s ≤ ‖y‖ →
        ‖y‖ ≤ Real.sqrt (‖G.z‖^2+2*‖G.z‖*‖u‖) + 1.6*G.s → y ∈ G.B j) :
    G.Initial u := by
  obtain ⟨A,V,W,a,v,w,e,m,h,k⟩ := prescribed (G.hs.trans_le G.len) l lt lu
  refine G.seed fine a v w e short (by rw [m]; exact middle) ?_
  intro j y f
  have r := Real.le_sqrt_of_sq_le k
  exact outer j y (by linarith only [h,(abs_le.mp f).1]) (by linarith only [r,(abs_le.mp f).2])

/-- A path towards the origin is selected before the source x is known.
Admissibility is tested at the actual endpoint used in the integral. -/
def Usable (P : Script) (v : ℂ) : Prop :=
  ∀ i j : ℤ, (G.p:ℤ) ∣ j-i → ∀ x ∈ G.S i, ‖x+G.rot j v‖ ≤ G.s →
    G.Runs i P j x (x+G.rot j v)

theorem usable {u : ℂ} (fine : G.err ≤ G.s/104) (init : G.Initial u) (n : ℕ) :
    ∃ (P : Script) (v : ℂ), P.size+1=2^(n+1) ∧ G.Usable P v ∧
      ‖v-u‖ < G.s/50*(52*(G.err/G.s))^(n+1) := by
  obtain ⟨d,shift,pos,h,small,k⟩ := G.shrink fine
  obtain ⟨P,v,sz,ev,ok⟩ := G.series shift pos h small init n
  refine ⟨P,v,sz,?_,?_⟩
  · intro i j h₀ x hx b
    have t := norm_add_le (x+G.rot j v) (G.rot j (u-v))
    rw [G.rot_norm,norm_sub_rev u v,G.rot_sub,show x+G.rot j v+(G.rot j u-G.rot j v) =
      x+G.rot j u by abel] at t
    have e := ev.trans (mul_le_of_le_one_right (by linarith [G.hs])
      (pow_le_one₀ pos.le (by linarith)))
    exact ok i j h₀ x hx (by linarith only [e,t,b,G.hs])
  · exact ev.trans_lt (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ k pos.le (Nat.succ_ne_zero n))
      (by linarith [G.hs]))

end RegularDissection.Frame.Direct.Diagram
