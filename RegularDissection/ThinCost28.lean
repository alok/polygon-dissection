import RegularDissection.MillionCost28

noncomputable section
namespace RegularDissection.Frame.Phase28

def bill (m n : ℕ) (C B a Z W : ℝ) :=
  (((m:ℝ)*C*41+n*B)/a+0.036*0.00420)/Z +
    (0.166+1/a^2)/W + 0.00000001

/-- C is the lattice determinant times the number of strip points.
B is the total bound for the disc. The two summands can share one flow. -/
theorem low_price {m n : ℕ} {C B a Z W r : ℝ} (ha : 750000 ≤ a)
    (hm : m ≤ 22) (hn : n ≤ 32) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hr : 0.715 ≤ r) (pay : 22*C*41+32*B ≤ 3150*r)
    (hw : (0.00420 ≤ Z ∧ 0.95 ≤ W) ∨ (0.00499 ≤ Z ∧ 0.59 ≤ W)) :
    bill m n C B a Z W < r + 0.211 := by
  have pa : 0 < a := by linarith
  have h₁ : ((m:ℝ)*C*41+n*B)/a ≤ 0.00420*r := by
    rw [div_le_iff₀ pa]
    have em : (m:ℝ) ≤ 22 := by exact_mod_cast hm
    have en : (n:ℝ) ≤ 32 := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_right em hc,mul_le_mul_of_nonneg_right en hb,
      pay,mul_le_mul_of_nonneg_right ha (show 0 ≤ r by linarith)]
  have h₂ : 1/a^2 ≤ 0.000000000002 := by
    rw [div_le_iff₀ (by positivity : 0 < a^2),sq]
    linarith only [mul_le_mul ha ha (by norm_num) pa.le]
  unfold bill
  rcases hw with ⟨hZ,hW⟩|⟨hZ,hW⟩
  · have p : (((m:ℝ)*C*41+n*B)/a+0.036*0.00420)/Z ≤ r+0.036 := by
      rw [div_le_iff₀ (by linarith : 0 < Z)]
      linarith only [h₁,mul_le_mul_of_nonneg_left hZ (show 0 ≤ r+0.036 by linarith)]
    have q : (0.166+1/a^2)/W ≤ 0.1748 := by
      rw [div_le_iff₀ (by linarith : 0 < W)]
      linarith only [hW,h₂]
    linarith only [p,q]
  · have p : (((m:ℝ)*C*41+n*B)/a+0.036*0.00420)/Z ≤ r-0.072 := by
      rw [div_le_iff₀ (by linarith : 0 < Z)]
      linarith only [h₁,hr,mul_le_mul_of_nonneg_left hZ (show 0 ≤ r-0.072 by linarith)]
    have q : (0.166+1/a^2)/W ≤ 0.282 := by
      rw [div_le_iff₀ (by linarith : 0 < W)]
      linarith only [hW,h₂]
    linarith only [p,q]

theorem discount {m n : ℕ} {C B a Z W : ℝ} (ha : 750000 ≤ a)
    (hm : m ≤ 22) (hn : n ≤ 32) (hc : 0 ≤ C) (hb : 0 ≤ B) (bd : B ≤ 43.78)
    (hw : (0.00420 ≤ Z ∧ 0.95 ≤ W) ∨ (0.00499 ≤ Z ∧ 0.59 ≤ W)) :
    (C ≤ 1.1592 → bill m n C B a Z W < 0.988) ∧
    (C ≤ 0.935 → bill m n C B a Z W < 0.926) := by
  constructor <;> intro h
  · have p := low_price (r:=0.777) ha hm hn hc hb (by norm_num) (by linarith) hw
    linarith only [p]
  · have p := low_price (r:=0.715) ha hm hn hc hb (by norm_num) (by linarith) hw
    linarith only [p]

end RegularDissection.Frame.Phase28
