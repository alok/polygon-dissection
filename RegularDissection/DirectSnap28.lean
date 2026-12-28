import RegularDissection.DirectScript28
noncomputable section
namespace RegularDissection.Frame.Direct

theorem ideal_scaled {T : ℝ} (ht : 0 < T) {u : ℂ} (hu : ‖u‖ ≤ 1.02*T) :
    ∃ A V : ℂ, ‖A‖ = T ∧ ‖V‖ = 1 ∧ 1.92 ≤ ‖1+V‖ ∧ offset A V (-V) = u := by
  have h : ‖u/(T:ℂ)‖ ≤ 1.02 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact (div_le_iff₀ ht).mpr hu
  obtain ⟨B,V,b,v,l,e⟩ := ideal (le_refl 1) h
  refine ⟨T*B,V,by simp [b,abs_of_pos ht],v,l,?_⟩
  rw [show offset (T*B) V (-V) = T*offset B V (-V) by unfold offset; ring,e,
    mul_div_cancel₀ _ (by exact_mod_cast ht.ne' : (T:ℂ) ≠ 0)]

/-- The first angle has an error multiplier equal to the ideal net length.
The other two angles are rounded independently. -/
theorem snap {A V W B U Z : ℂ} {T h k : ℝ}
    (ht : 0 ≤ T) (hk : 0 ≤ k)
    (a : ‖A‖=T) (v : ‖V‖=1) (z : ‖Z‖=1)
    (ha : ‖A-B‖ ≤ T*(h/2)) (hv : ‖V-U‖ ≤ k/2) (hw : ‖W-Z‖ ≤ h/2)
    (short : ‖1-U‖*‖1-Z‖ ≤ 2) :
    ‖offset A V W-offset B U Z‖ ≤ T*(2*h+k) := by
  have t : ‖(A-B)*(1-U)*(1-Z)‖ ≤ T*h := by
    rw [norm_mul,norm_mul,mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left short (norm_nonneg (A-B)),ha]
  have r : ‖A*(U-V)*(1-Z)‖ ≤ T*k := by
    rw [norm_mul,norm_mul,a,norm_sub_rev,mul_assoc]
    have m := mul_le_mul hv (two z) (norm_nonneg _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left m ht]
  have q : ‖A*(1-V)*(W-Z)‖ ≤ T*h := by
    rw [norm_mul,norm_mul,a,mul_assoc]
    have m := mul_le_mul (two v) hw (norm_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left m ht]
  rw [show offset A V W-offset B U Z =
    (A-B)*(1-U)*(1-Z)+A*(U-V)*(1-Z)-A*(1-V)*(W-Z) by unfold offset; ring]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add t r)) q).trans (by apply le_of_eq;ring))

end RegularDissection.Frame.Direct
