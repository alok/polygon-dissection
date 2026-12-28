import RegularDissection.GlideAxes

/-! A triangle contributes two crossings precisely in its interior.
The three coefficients are the signed areas opposite the vertices. -/
namespace RegularDissection.Glide

private theorem split_signs {a b c x y z : ℝ}
    (ha : 0 < a) (hb : b < 0) (hc : c < 0)
    (ht : 0 < x+y+z) (hw : a*x+b*y+c*z = 0)
    (hy : y ≠ 0) (hz : z ≠ 0) :
    sign y + sign z = if 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z then 2 else 0 := by
  rcases hy.lt_or_gt with h|h <;> rcases hz.lt_or_gt with k|k
  · have h₁ := mul_pos_of_neg_of_neg hb h
    have h₂ := mul_pos_of_neg_of_neg hc k
    have h₃ := mul_pos ha (show 0 < x by linarith)
    linarith
  · simp [sign,h,k,not_lt.mpr h.le,not_le.mpr h]
  · simp [sign,h,k,not_lt.mpr k.le,not_le.mpr k]
  · have h₁ := mul_neg_of_neg_of_pos hb h
    have h₂ := mul_neg_of_neg_of_pos hc k
    have h₃ : 0 ≤ x := by
      by_contra! hn
      linarith [mul_neg_of_pos_of_neg ha hn]
    simp [sign,h,k,h₃,h.le,k.le]

private theorem same_signs {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hw : a*x+b*y+c*z = 0) (hx : x ≠ 0) :
    ¬ (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) := by
  rintro ⟨h,k,l⟩
  linarith [mul_pos ha (lt_of_le_of_ne h (Ne.symm hx)),mul_nonneg hb.le k,mul_nonneg hc.le l]

theorem barycentric {a b c x y z : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (ht : 0 < x+y+z) (hw : a*x+b*y+c*z = 0) :
    tally b c x + tally c a y + tally a b z =
      if 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z then 2 else 0 := by
  have h₀ : -a*x + -b*y + -c*z = 0 := by linarith
  have k₁ : (0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ x) ↔ (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) := by tauto
  have k₂ : (0 ≤ z ∧ 0 ≤ x ∧ 0 ≤ y) ↔ (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) := by tauto
  rcases ha.lt_or_gt with ha|ha <;> rcases hb.lt_or_gt with hb|hb <;> rcases hc.lt_or_gt with hc|hc
  · have h := same_signs (neg_pos.mpr ha) (neg_pos.mpr hb) (neg_pos.mpr hc) h₀ hx
    simp [tally,flag_le ha.le,flag_le hb.le,flag_le hc.le,h]
  · simp only [tally,flag_le ha.le,flag_le hb.le,flag_pos hc]
    simpa [k₂] using split_signs hc ha hb (x:=z) (by linarith) (by linarith) hx hy
  · simp only [tally,flag_le ha.le,flag_pos hb,flag_le hc.le]
    simpa [k₁,add_comm] using split_signs hb hc ha (x:=y) (by linarith) (by linarith) hz hx
  · simp only [tally,flag_le ha.le,flag_pos hb,flag_pos hc]
    simpa using split_signs (neg_pos.mpr ha) (neg_lt_zero.mpr hb) (neg_lt_zero.mpr hc) ht h₀ hy hz
  · simp only [tally,flag_pos ha,flag_le hb.le,flag_le hc.le]
    simpa using split_signs ha hb hc ht hw hy hz
  · simp only [tally,flag_pos ha,flag_le hb.le,flag_pos hc]
    simpa [k₁,add_comm] using split_signs (neg_pos.mpr hb) (neg_lt_zero.mpr hc)
      (neg_lt_zero.mpr ha) (x:=y) (by linarith) (by linarith) hz hx
  · simp only [tally,flag_pos ha,flag_pos hb,flag_le hc.le]
    simpa [k₂] using split_signs (neg_pos.mpr hc) (neg_lt_zero.mpr ha)
      (neg_lt_zero.mpr hb) (x:=z) (by linarith) (by linarith) hx hy
  · have h := same_signs ha hb hc hw hx
    simp [tally,flag_pos ha,flag_pos hb,flag_pos hc,h]

end RegularDissection.Glide
