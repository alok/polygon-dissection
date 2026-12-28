import RegularDissection.AxisCount28

namespace RegularDissection.Frame.Phase28

/-- Replace the old strip estimate requiring t ≥ 2508.
    Here t is the square root of the large rotation order. -/
theorem high_cost28 {t X Y L : ℝ} (ht : 1732 ≤ t) (hl : 1 ≤ L) (hu : 140*L ≤ t)
    (hx : X ≤ 39.8*L+3.3) (hy : Y ≤ 1.73) :
    (2*X+46*Y)*(28+7*L)/(0.00688*t^2) + 0.254 + 0.00001 + 0.001/0.078 < 6.23 := by
  have pt : 0 < t := by linarith
  have px : 2*X+46*Y ≤ (79.6/140+(2*3.3+46*1.73)/1732)*t := by linarith
  have py : 28+7*L ≤ (7/140+28/1732)*t := by linarith
  have hp : (2*X+46*Y)*(28+7*L)/(0.00688*t^2) < 5.947 := by
    apply (div_lt_iff₀ (by positivity : 0 < 0.00688*t^2)).mpr
    apply lt_of_le_of_lt (mul_le_mul px py (by linarith) (by positivity))
    linarith only [sq_pos_of_pos pt]
  linarith only [hp]

/-- A common estimate on both rings, preserving which two lower bounds
    occur together on the same edge. The residual term has been rounded up. -/
theorem double_cost28 {a Z W : ℝ} {m : ℕ} (ha : 1000000 ≤ a) (hm : m ≤ 32)
    (hw : (0.00420 ≤ Z ∧ 0.95 ≤ W) ∨ (0.00499 ≤ Z ∧ 0.59 ≤ W)) :
    ((m : ℝ)*99/a + 0.063*0.00420)/Z + (0.124 + 1/a^2)/W < 0.95 := by
  have pa : 0 < a := by linarith
  have hm' : (m:ℝ) ≤ 32 := by exact_mod_cast hm
  have h₁ : (m:ℝ)*99/a ≤ 0.003168 := by
    rw [div_le_iff₀ pa]
    linarith
  have h₂ : 1/a^2 ≤ 0.000000000001 := by
    rw [div_le_iff₀ (by positivity : 0 < a^2)]
    have he := mul_le_mul ha ha (by norm_num) pa.le
    rw [sq]
    linarith only [he]
  rcases hw with ⟨hZ,hW⟩ | ⟨hZ,hW⟩
  · have p : ((m:ℝ)*99/a + 0.063*0.00420)/Z ≤ 0.818 := by
      rw [div_le_iff₀ (by linarith : 0 < Z)]
      linarith only [h₁,hZ]
    have q : (0.124 + 1/a^2)/W ≤ 0.131 := by
      rw [div_le_iff₀ (by linarith : 0 < W)]
      linarith only [h₂,hW]
    linarith only [p,q]
  · have p : ((m:ℝ)*99/a + 0.063*0.00420)/Z ≤ 0.689 := by
      rw [div_le_iff₀ (by linarith : 0 < Z)]
      linarith only [h₁,hZ]
    have q : (0.124 + 1/a^2)/W ≤ 0.211 := by
      rw [div_le_iff₀ (by linarith : 0 < W)]
      linarith only [h₂,hW]
    linarith only [p,q]

/-- Direct use of the actual visit count, including distinct entrance classes. -/
theorem physical_cost28 {N : ℕ} {T : Data N} {U : Finset (Visit N)}
    {x : ℂ} {i : ℕ} {arc : ℂ → ℕ → ℝ}
    {D : ℝ} {α : Type*} {E : Data 1}
    {S : Finset α} {event : α → Visit 1} {path : α → Road}
    (arg : ℂ → ℝ) (L : Layout T U 7 2)
    (ha : deviations T U (physicalAngle arg T x i) 0.36 0.78 0.227 0.229 0.016)
    (g : Visible T x i U arc (0.148*D) (0.315*D))
    (e : Entry E x i S event path arc (1.011*D) (0.315*D)) (hd : 0 < D)
    {Z W : ℝ} (hA : 1000000 ≤ (T.a:ℝ))
    (hw : (0.00420 ≤ Z ∧ 0.95 ≤ W) ∨ (0.00499 ≤ Z ∧ 0.59 ≤ W)) :
    let m := U.card + entries S event false + entries S event true
    ((m : ℝ)*99/T.a + 0.063*0.00420)/Z + (0.124 + 1/(T.a:ℝ)^2)/W < 0.95 := by
  exact double_cost28 hA (thirty_two arg L ha g e hd) hw

end RegularDissection.Frame.Phase28
