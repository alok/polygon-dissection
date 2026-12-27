import RegularDissection.Wedge

/-! A single inward translation sends every point in the outer part of
a basic triangle into the smaller polygon. -/
noncomputable section
open Set Pentagon
open OddFour (vertex alpha polygon reflect_mem_polygon_iff)
namespace RegularDissection.Blocks.Wedge
open Fan
variable {n : ℕ} {s l : ℝ}

theorem radial_add (n : ℕ) (x y : Plane) : radial n (x+y) = radial n x + radial n y := by
  simp only [radial,map_add,plane_add_apply,add_div]

theorem u_add (n : ℕ) (x y : Plane) : u n (x+y) = u n x + u n y := by
  simp only [u,map_add,plane_add_apply,add_div,neg_add]

theorem radial_smul (n : ℕ) (x : Plane) (t : ℝ) : radial n (t • x) = t * radial n x := by
  simp only [radial,map_smul,plane_smul_apply,mul_div_assoc]

theorem u_smul (n : ℕ) (x : Plane) (t : ℝ) : u n (t • x) = t * u n x := by
  simp only [u,map_smul,plane_smul_apply,mul_div_assoc,mul_neg]

theorem K_subset (hn : 3 ≤ n) (hs : 0 < s) : K n s ⊆ enlarged n s := by
  intro x hx
  have hz := (mem_half hn _).mp ((half_eq hn hs x).mp hx)
  have h₂ : A n (s⁻¹ • x) ∈ triangle n := by
    have hh := hz.1
    change reflectIsometry _ ∈ _ at hh
    rw [mem_triangle hn] at hh ⊢
    simp only [reflectIsometry_apply_zero,reflectIsometry_apply_one,mul_neg,neg_neg] at hh
    exact ⟨hh.1,hh.2.2,hh.2.1⟩
  change s⁻¹ • x ∈ polygon n
  exact (A n).injective.mem_set_image.mp (triangle_subset hn h₂)

theorem frame_subset (hn : 3 ≤ n) (hs : 0 < s) {x : Plane} (h₁ : -radial n x ≤ u n x)
    (h₂ : u n x ≤ radial n x) (h₃ : radial n x ≤ s) : x ∈ enlarged n s := by
  change s⁻¹ • x ∈ polygon n
  apply (A n).injective.mem_set_image.mp
  apply triangle_subset hn
  rw [mem_triangle hn,map_smul]
  obtain ⟨hc,ht⟩ := positive hn
  simp only [plane_smul_apply,← div_eq_inv_mul,← mul_div_assoc,← neg_div]
  rw [div_le_iff₀ hs,div_le_div_iff_of_pos_right hs,div_le_div_iff_of_pos_right hs]
  rw [u,neg_le_neg_iff,radial,div_le_div_iff₀ ht hc] at h₁
  rw [u,← neg_div,radial,div_le_div_iff₀ ht hc] at h₂
  rw [radial,div_le_iff₀ hc] at h₃
  exact ⟨by linarith,by linarith,by linarith⟩

variable [NeZero n]

theorem vertex_zero (hn : 3 ≤ n) :
    radial n (vertex n 0) = 1 ∧ u n (vertex n 0) = 1 := by
  obtain ⟨hc,ht⟩ := positive hn
  simp [radial,u,A,vertex,right,height,show Real.cos (alpha n) ≠ 0 from hc.ne',
    show Real.sin (alpha n) ≠ 0 from ht.ne']

theorem A_one (hn : 3 ≤ n) : A n (vertex n 1) = upper n := by
  have h₁ : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have he : 2*Real.pi/n - alpha n = alpha n := by unfold alpha; ring
  change A n (vertex n 1) = !₂[Real.cos (alpha n),Real.sin (alpha n)]
  conv_rhs => rw [← he]
  apply Pentagon.Plane.ext <;> simp [A,vertex,h₁,Real.sin_sub,Real.cos_sub] <;> ring

theorem vertex_one (hn : 3 ≤ n) :
    radial n (vertex n 1) = 1 ∧ u n (vertex n 1) = -1 := by
  obtain ⟨hc,ht⟩ := positive hn
  simp [radial,u,A_one hn,upper,hc.ne',ht.ne']

theorem move_in (hn : 3 ≤ n) (hl : 0 < l) (hs : 3*l ≤ s)
    {x : Plane} (hx : x ∈ K n s) (he : x ∉ enlarged n (s-l)) :
    x + (-l) • vertex n 0 ∈ enlarged n (s-l) := by
  have ht : 0 < s-l := by linarith
  obtain ⟨hp,hq,hr⟩ := (mem x).mp hx
  have hd : s-l < radial n x := lt_of_not_ge fun h =>
    he (K_subset hn ht ((mem x).mpr ⟨hp,hq,h⟩))
  unfold v at hq
  obtain ⟨h₀,h₁⟩ := vertex_zero (n := n) hn
  apply frame_subset hn ht <;>
    simp only [radial_add,radial_smul,u_add,u_smul,h₀,h₁] <;> linarith

end RegularDissection.Blocks.Wedge
