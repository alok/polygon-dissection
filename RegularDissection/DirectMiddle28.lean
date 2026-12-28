import RegularDissection.DirectAngles28

noncomputable section
namespace RegularDissection.Frame.Direct

/-- The prescribed intermediate radius L may be larger than T.
No inverse trigonometric functions, nor any lower bound on ‖u‖. -/
theorem prescribed {T L : ℝ} {u : ℂ}
    (t : 0 < T) (l : 0 < L) (lt : L ≤ 2*T) (lu : ‖u‖ ≤ 2*L) :
    ∃ A V W : ℂ, ‖A‖=T ∧ ‖V‖=1 ∧ ‖W‖=1 ∧ offset A V W=u ∧
      ‖A*(1-V)‖=L ∧ T ≤ ‖A-u‖ ∧ ‖A-u‖^2 ≤ T^2+2*T*‖u‖ := by
  let a := L/T
  let b := ‖u‖/L
  have ha : 0 ≤ a := (div_pos l t).le
  have hb : 0 ≤ b := div_nonneg (norm_nonneg _) l.le
  have ta : T*a = L := mul_div_cancel₀ _ t.ne'
  have lb : L*b = ‖u‖ := mul_div_cancel₀ _ l.ne'
  have sz : T*(a*b)=‖u‖ := by rw [← mul_assoc,ta,lb]
  obtain ⟨X,nx,rx,ix,hx⟩ := factor ha ((div_le_iff₀ t).mpr lt)
  obtain ⟨Y,ny,ry,iy,hy⟩ := factor hb ((div_le_iff₀ l).mpr lu)
  let P := X*Y
  let A := (T:ℂ)*turn u.arg / P
  let V := 1-a*X
  let W := 1-b*Y
  have np : ‖P‖=1 := by unfold P; rw [norm_mul,nx,ny,mul_one]
  have na : ‖A‖=T := by
    unfold A
    rw [norm_div,np,div_one,norm_mul,unit,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos t]
  have S : (1-V)*(1-W)=(a*b:ℝ)*P := by
    unfold V W P; rw [Complex.ofReal_mul]; ring
  have E : A*((a*b:ℝ)*P)=u := by
    rw [mul_left_comm,show A*P=T*turn u.arg from div_mul_cancel₀ _
      (norm_ne_zero_iff.mp (by rw [np];norm_num)),← mul_assoc,mul_comm _ (T:ℂ),
      ← Complex.ofReal_mul,sz]
    exact Complex.norm_mul_exp_arg_mul_I _
  refine ⟨A,V,W,na,hx,hy,by rw [offset,mul_assoc,S,E],?_,?_⟩
  · rw [show 1-V=a*X by unfold V;ring,norm_mul,na,norm_mul,nx,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,ta]
  have R : ‖A-u‖ = T*‖1-(a*b:ℝ)*P‖ := by
    rw [← E]
    rw [show A-A*((a*b:ℝ)*P)=A*(1-(a*b:ℝ)*P) by ring,norm_mul,na]
  obtain ⟨d,e⟩ := radial_sq ha hb nx ny rx ry ix iy
  rw [R]
  constructor
  · have h : 1 ≤ ‖1-(a*b:ℝ)*P‖ := by
      change 1 ≤ ‖1-(a*b:ℝ)*P‖^2 at d
      nlinarith only [d,norm_nonneg (1-(a*b:ℝ)*P)]
    exact le_mul_of_one_le_right t.le h
  · rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left e (sq_nonneg T)).trans
    rw [← sz]
    exact le_of_eq (by ring)

end RegularDissection.Frame.Direct
