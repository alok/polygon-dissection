import RegularDissection.DirectIdeal28
noncomputable section
namespace RegularDissection.Frame.Direct

theorem two {V : ℂ} (v : ‖V‖=1) : ‖1-V‖ ≤ 2 := by
  simpa [v,one_add_one_eq_two] using norm_sub_le (1:ℂ) V

/-- Round V first. Only the defect of W from the antipode of the
already rounded V matters. There is no Dirichlet or order-ratio input. -/
theorem estimate {A B V U W : ℂ} {T h k : ℝ} (ht : 0 ≤ T)
    (a : ‖A‖=T) (b : ‖B‖=T) (v : ‖V‖=1) (u : ‖U‖=1)
    (ha : ‖A-B‖ ≤ T*(h/2)) (hv : ‖V-U‖ ≤ k/2) (hw : ‖W+V‖ ≤ h/2) :
    ‖offset A V W-offset B U (-U)‖ ≤ T*(2*h+k) := by
  have p : ‖A*(1-V)*(W+V)‖ ≤ T*h := by
    rw [norm_mul,norm_mul,a]
    have g := mul_le_mul (two v) hw (norm_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left g ht]
  have q : ‖(A-B)*(1-V^2)‖ ≤ T*h := by
    rw [norm_mul]
    have g := two (V:=V^2) (by rw [norm_pow,v,one_pow])
    have d := mul_le_mul_of_nonneg_left g (norm_nonneg (A-B))
    linarith only [d,ha]
  have r : ‖B*(U-V)*(U+V)‖ ≤ T*k := by
    have f : ‖U+V‖ ≤ 2 := by simpa [u,v,one_add_one_eq_two] using norm_add_le U V
    rw [norm_mul,norm_mul,b,norm_sub_rev]
    have g := mul_le_mul_of_nonneg_left f (norm_nonneg (V-U))
    linarith only [mul_le_mul_of_nonneg_left g ht,mul_le_mul_of_nonneg_left hv ht]
  have e : offset A V W-offset B U (-U) =
      (A-B)*(1-V^2)+B*(U-V)*(U+V)-A*(1-V)*(W+V) := by unfold offset; ring
  rw [e]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add q r)) p).trans
    (by apply le_of_eq; ring))

theorem between {A B V U : ℂ} {T k : ℝ} (ht : 0 ≤ T)
    (a : ‖A‖=T) (b : ‖B‖=T) (long : 1.92 ≤ ‖1+U‖) (hv : ‖V-U‖ ≤ k/2) :
    ‖A*(1-V)‖ ≤ ‖offset B U (-U)‖ / 1.92 + T*(k/2) := by
  have h : ‖1-V‖ ≤ ‖1-U‖+k/2 := by
    rw [show (1:ℂ)-V=1-U-(V-U) by ring]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hv)
  unfold offset
  rw [sub_neg_eq_add,norm_mul,a,norm_mul,norm_mul,b]
  apply (mul_le_mul_of_nonneg_left h ht).trans
  rw [mul_add]
  exact add_le_add ((le_div_iff₀ (by norm_num : (0:ℝ)<1.92)).mpr
    (mul_le_mul_of_nonneg_left long (mul_nonneg ht (norm_nonneg (1-U))))) le_rfl

end RegularDissection.Frame.Direct
