import RegularDissection.CenterPush28

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
open Center
variable (G : Diagram)

def chordQ := G.z*(1-turn (G.q*G.t))
def jump (i j : ℤ) (w : ℂ) : Prop :=
  ((G.p:ℤ) ∣ j-i ∧ w=0) ∨ ∃ a : ℤ, (G.p:ℤ) ∣ a-i ∧
    (G.p:ℤ) ∣ a+G.q-j ∧ w=ray G.z G.t a-ray G.z G.t (a+G.q)

theorem chord_rot (a : ℤ) :
    ray G.z G.t a-ray G.z G.t (a+G.q) = G.chordQ*dir G.t a := by
  have e : dir G.t (a+G.q) = dir G.t a*turn (G.q*G.t) := by
    unfold dir
    rw [← Direct.add,Int.cast_add,Int.cast_natCast,add_mul]
  unfold ray chordQ
  rw [e]
  ring

theorem fan (fq : ‖G.z‖*(G.q*G.t) ≤ G.s/2) (fp : G.step ≤ 1/2) :
    Center.Fan G.jump ‖G.chordQ‖ (‖G.chordQ‖/4) ∧ ‖G.chordQ‖ ≤ G.s/2 := by
  have theta : 0 < (G.q:ℝ)*G.t := mul_pos (Nat.cast_pos.mpr G.hq) G.ht
  have angle : G.q*G.t < Real.pi := by
    have h := mul_le_mul_of_nonneg_right G.len theta.le
    apply lt_of_mul_lt_mul_left _ G.hs.le
    linarith only [h,fq,mul_lt_mul_of_pos_left Real.pi_gt_three G.hs,G.hs]
  have lower := Real.sin_pos_of_pos_of_lt_pi theta angle
  have c : 0 < ‖G.chordQ‖ := by
    rw [chordQ,norm_mul]
    apply mul_pos (G.hs.trans_le G.len)
    have u := Complex.abs_im_le_norm (turn (G.q*G.t)-1)
    rw [norm_sub_rev,Complex.sub_im,Complex.one_im,sub_zero,turn,
        Complex.exp_ofReal_mul_I_im] at u
    exact lower.trans_le ((le_abs_self _).trans u)
  have same (a : ℤ) : ‖G.chordQ*dir G.t a‖ = ‖G.chordQ‖ := by
    rw [norm_mul,show ‖dir G.t a‖=1 from unit _,mul_one]
  refine ⟨⟨c,?_,?_⟩,?_⟩
  · rintro i j v (⟨_,rfl⟩|⟨a,_,_,rfl⟩)
    · rw [norm_zero]; exact c.le
    rw [G.chord_rot,same]
  · intro i
    refine ⟨i+G.q,?_⟩
    intro w hw
    obtain ⟨k,hk⟩ := Direct.round (G.chordQ*dir G.t i) w (hw.trans (same i).symm :
      ‖w‖=‖G.chordQ*dir G.t i‖) G.mesh.1
    refine ⟨G.chordQ*dir G.t (i+G.p*k),.inr ⟨i+G.p*k,⟨k,by ring⟩,
      ⟨k,by ring⟩,(G.chord_rot _).symm⟩,?_⟩
    rw [translate,← mul_assoc]
    rw [same] at hk
    unfold step at fp
    linarith only [hk,mul_le_mul_of_nonneg_left fp c.le]
  rw [chordQ,norm_mul,norm_sub_rev]
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg G.z)).trans fq
  simpa [turn,abs_of_pos theta] using Direct.dist (G.q*G.t) 0

end RegularDissection.Frame.Direct.Diagram
