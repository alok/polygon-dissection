import RegularDissection.IntegerRay

/-! The signed index is measured from the inward normal of the first edge. -/
noncomputable section
open Set Pentagon
open OddFour (alpha)
namespace RegularDissection.Blocks.Wedge
open Fan
variable {n : ℕ} [NeZero n] {d e : ℤ}

def normal (n : ℕ) (d : ℤ) := ray n (d+1+n)

theorem turn_normal (d : ℤ) : A n (normal n d) = -ray n d := by
  rw [normal,ray.minus,map_neg,A]
  have he : -alpha n = ((-1 : ℤ) : ℝ) * alpha n := by norm_num
  rw [he,ray.move_angle,show (-1:ℤ)+(d+1) = d by ring]

theorem normal_radial (d : ℤ) : radial n (normal n d) =
    -Real.cos (d * alpha n) / right n := by
  simp [radial,turn_normal,ray.xy]

theorem normal_u (d : ℤ) : u n (normal n d) = Real.sin (d * alpha n) / height n := by
  simp [u,turn_normal,ray.xy,neg_div]

theorem angle_bounds (hd : -(n:ℤ) ≤ 2*d) (he : 2*d ≤ n) :
    d * alpha n ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
  have ha : 0 < alpha n := by have := NeZero.ne n; unfold alpha; positivity
  have h₁ : -(n:ℝ) ≤ 2*d := by exact_mod_cast hd
  have h₂ : 2*(d:ℝ) ≤ n := by exact_mod_cast he
  constructor <;> linarith [mul_le_mul_of_nonneg_right h₁ ha.le,
    mul_le_mul_of_nonneg_right h₂ ha.le,ray.pi (n := n)]

theorem nonincreasing (hn : 3 ≤ n) (hd : -(n:ℤ) ≤ 2*d) (he : 2*d ≤ n) :
    radial n (normal n d) ≤ 0 := by
  rw [normal_radial]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc (angle_bounds hd he))) (positive hn).1.le

theorem inward (hn : 3 ≤ n) (hd : -(n:ℤ) < 2*d) (he : 2*d < n) :
    radial n (normal n d) < 0 := by
  have ha : 0 < alpha n := by have := NeZero.ne n; unfold alpha; positivity
  have h₁ : -(n:ℝ) < 2*d := by exact_mod_cast hd
  have h₂ : 2*(d:ℝ) < n := by exact_mod_cast he
  rw [normal_radial]
  apply div_neg_of_neg_of_pos _ (positive hn).1
  apply neg_neg_of_pos
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [mul_lt_mul_of_pos_right h₁ ha,
    mul_lt_mul_of_pos_right h₂ ha,ray.pi (n := n)]

theorem on_left (hn : 3 ≤ n) (hd : -(n:ℤ) ≤ 2*d) (h : d < 0) :
    0 ≤ v n (normal n d) := by
  have ha : 0 < alpha n := by have := NeZero.ne n; unfold alpha; positivity
  obtain ⟨hc,hs⟩ := positive hn
  obtain ⟨hl,_⟩ := angle_bounds hd (by omega)
  have hh : (d:ℝ)+1 ≤ 0 := by exact_mod_cast (by omega : d+1 ≤ 0)
  have ht : Real.sin (d * alpha n + alpha n) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [mul_nonpos_of_nonpos_of_nonneg hh ha.le])
      (by linarith [Real.pi_pos])
  rw [Real.sin_add] at ht
  rw [v,normal_u,normal_radial,sub_nonneg,div_le_div_iff₀ hs hc,right,height]
  linarith

theorem on_right (hn : 3 ≤ n) (h : 0 ≤ e) (he : 2*e ≤ n) :
    0 ≤ u n (normal n e) := by
  have ha : 0 < alpha n := by have := NeZero.ne n; unfold alpha; positivity
  obtain ⟨_,hr⟩ := angle_bounds (by omega) he
  rw [normal_u]
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [Real.pi_pos])) (positive hn).2.le

theorem equal_components (hn : 3 ≤ n) (hd : -(n:ℤ) ≤ 2*d) (h₁ : d < 0)
    (h₂ : 0 ≤ e) (he : 2*e ≤ n)
    (h : radial n (normal n d) = radial n (normal n e)) : d+e = 0 := by
  have ha : 0 < alpha n := by have := NeZero.ne n; unfold alpha; positivity
  obtain ⟨hl,_⟩ := angle_bounds hd (by omega)
  obtain ⟨_,hr⟩ := angle_bounds (by omega) he
  rw [normal_radial,normal_radial,div_left_inj₀ (positive hn).1.ne',neg_inj] at h
  have h' : -((d:ℝ) * alpha n) = e * alpha n := by
    apply Real.strictAntiOn_cos.injOn _ _ (by rw [Real.cos_neg,h])
    · exact ⟨neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h₁.le)
        ha.le),by linarith [Real.pi_pos]⟩
    exact ⟨by positivity,by linarith [Real.pi_pos]⟩
  rw [← neg_mul] at h'
  have he' : -d = e := by exact_mod_cast mul_right_cancel₀ ha.ne' h'
  omega

end RegularDissection.Blocks.Wedge
