import RegularDissection.DirectAngles28
import RegularDissection.DirectChord28

noncomputable section
namespace RegularDissection.Frame.Direct

/-- The difference of two vectors on the very same circle realizes
every displacement of norm at most twice the radius, zero included. -/
theorem paired {L : ℝ} (l : 0 < L) {u : ℂ} (hu : ‖u‖ ≤ 2*L) :
    ∃ A C : ℂ, ‖A‖=L ∧ ‖C‖=L ∧ A-C=u := by
  let b := ‖u‖/L
  have hb : 0 ≤ b := div_nonneg (norm_nonneg _) l.le
  have lb : L*b = ‖u‖ := mul_div_cancel₀ _ l.ne'
  obtain ⟨X,nx,_,_,hx⟩ := factor hb ((div_le_iff₀ l).mpr hu)
  let A := (L:ℂ)*turn u.arg / X
  have na : ‖A‖=L := by
    unfold A
    rw [norm_div,nx,div_one,norm_mul,unit,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos l]
  refine ⟨A,A*(1-b*X),na,by rw [norm_mul,na,hx,mul_one],?_⟩
  rw [show A-A*(1-b*X)=(b:ℂ)*(A*X) by ring,
      show A*X=L*turn u.arg from div_mul_cancel₀ _
        (norm_ne_zero_iff.mp (by rw [nx];norm_num)),← mul_assoc,mul_comm _ (L:ℂ),
      ← Complex.ofReal_mul,lb]
  exact Complex.norm_mul_exp_arg_mul_I _

theorem same_mesh {L h : ℝ} {K u : ℂ} (k : ‖K‖=L) (l : 0 < L)
    (hh : 0 < h) (hu : ‖u‖ ≤ 2*L) :
    ∃ a c : ℤ, ‖K*dir h a-K*dir h c-u‖ ≤ L*h ∧ ‖K*dir h a-K*dir h c‖ ≤ 2*L := by
  obtain ⟨A,C,p,q,e⟩ := paired l hu
  obtain ⟨a,ha⟩ := round K A (p.trans k.symm) hh
  obtain ⟨c,hc⟩ := round K C (q.trans k.symm) hh
  rw [k] at ha hc
  refine ⟨a,c,?_,?_⟩
  · rw [← e,show K*dir h a-K*dir h c-(A-C)= (K*dir h a-A)-(K*dir h c-C) by abel]
    exact (norm_sub_le _ _).trans (by linarith only [ha,hc])
  · apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,k,show ‖dir h a‖=1 from unit _,show ‖dir h c‖=1 from unit _]
    exact le_of_eq (by ring)

end RegularDissection.Frame.Direct
