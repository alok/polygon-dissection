import RegularDissection.GlideBorder

/-! Crossings of the whole vertical line through the test point.
Both half-rays are counted, so a region of winding one contributes two. -/
noncomputable section
namespace RegularDissection.Glide

def sign (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0
def area (u v : ℂ) := u.re*v.im-u.im*v.re
def flag (x : ℝ) : ℤ := if 0 < x then 1 else 0
def edge (u v : ℂ) : ℤ :=
  if flag u.re = flag v.re then 0 else sign (area u v)
def crossing (z a b : ℂ) := edge (a-z) (b-z)

theorem sign_neg (x : ℝ) : sign (-x) = - sign x := by
  rcases lt_trichotomy 0 x with h|h|h
  · simp [sign,h,not_lt.mpr h.le]
  · subst x
    simp [sign]
  · simp [sign,h,not_lt.mpr h.le]

theorem sign_scaled {x : ℝ} (hx : 0 < x) (y : ℝ) : sign (x*y) = sign y := by
  have h : x*y < 0 ↔ y < 0 := by
    rw [← mul_zero x,mul_lt_mul_iff_right₀ hx,mul_zero]
  simp only [sign,mul_pos_iff_of_pos_left hx,h]

theorem flag_pos {x : ℝ} (h : 0 < x) : flag x = 1 := by simp [flag,h]
theorem flag_le {x : ℝ} (h : x ≤ 0) : flag x = 0 := by simp [flag,not_lt.mpr h]

theorem edge_reverse (u v : ℂ) : edge u v = -edge v u := by
  have h : area v u = -area u v := by unfold area; ring
  simp only [edge,eq_comm (a := flag v.re) (b := flag u.re),h,sign_neg]
  split <;> simp

theorem crossing_reverse (z a b : ℂ) : crossing z a b = -crossing z b a := edge_reverse _ _

theorem rises (a w : ℂ) (t s : ℝ)
    (ht : (a+t*w).re ≤ 0) (hs : 0 < (a+s*w).re) :
    edge (a+t*w) (a+s*w) = sign (w.re * area a w) := by
  have h : 0 < (a+s*w).re - (a+t*w).re := sub_pos.mpr (lt_of_le_of_lt ht hs)
  have hst : s-t ≠ 0 := sub_ne_zero.mpr (fun e => by subst s; exact hs.not_ge ht)
  rw [edge,flag_le ht,flag_pos hs,ite_eq_right (by decide : (0:ℤ) ≠ 1),← sign_scaled h,
    ← sign_scaled (sq_pos_of_ne_zero hst) (w.re * area a w)]
  congr 1
  simp only [area,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem line_formula (a w : ℂ) (t s : ℝ) :
    edge (a+t*w) (a+s*w) =
    (flag (a+s*w).re - flag (a+t*w).re) * sign (w.re*area a w) := by
  rcases lt_or_ge 0 (a+t*w).re with ht|ht <;> rcases lt_or_ge 0 (a+s*w).re with hs|hs
  · rw [edge,flag_pos ht,flag_pos hs]; simp
  · rw [edge_reverse,rises a w s t hs ht]
    rw [flag_pos ht,flag_le hs]; ring
  · rw [rises a w t s ht hs]
    rw [flag_pos hs,flag_le ht]; ring
  · rw [edge,flag_le ht,flag_le hs]; simp

theorem crossing_along (z a w : ℂ) : Along (crossing z) a w := by
  rintro _ _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ ⟨t,rfl⟩
  have h (c : ℝ) : a + c*w - z = (a-z)+c*w := by ring
  simp only [crossing,h,line_formula]
  ring

end RegularDissection.Glide
