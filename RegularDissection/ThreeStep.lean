import RegularDissection.ColumnWords

/-! Differences between adjacent letters have period three. The common
three-step difference has order dividing m, with no restriction on 3 ∣ m. -/
noncomputable section
namespace RegularDissection.Tri.Columns
variable {m : ℕ} [NeZero m]

def delta (m : ℕ) [NeZero m] (i : ℤ) := letter m i * (letter m (i-1))⁻¹

theorem delta_alt (i : ℤ) :
    delta m (i+1) = (letter m (i-1))⁻¹ * letter m i := by
  rw [delta,add_sub_cancel_right,mul_inv_eq_iff_eq_mul,mul_assoc,eq_inv_mul_iff_mul_eq,flat]

theorem delta_next (i : ℤ) :
    delta m (i+2) = (letter m i)⁻¹ * letter m (i+1) := by
  rw [show i+2 = i+1+1 by omega,delta_alt,add_sub_cancel_right]

theorem delta_three (i : ℤ) : delta m (i+3) = delta m i := by
  rw [show i+3 = i+1+2 by omega,delta_next,delta,inv_mul_eq_iff_eq_mul,
    ← mul_assoc,eq_mul_inv_iff_mul_eq]
  have h := slope (m := m) (i+1)
  rw [add_sub_cancel_right,show i+1-2 = i-1 by omega] at h
  exact h.symm

def period (m : ℕ) [NeZero m] (i : ℤ) := letter m (i+3) * (letter m i)⁻¹

theorem period_succ (i : ℤ) : period m (i+1) = period m i := by
  have h := delta_three (m := m) (i+2)
  rw [show i+2+3 = i+3+2 by omega,delta_next,delta_next] at h
  rw [period,period,mul_inv_eq_iff_eq_mul,mul_assoc,show i+1+3=i+3+1 by omega]
  exact (inv_mul_eq_iff_eq_mul.mp h)

theorem period_shift (i : ℤ) (k : ℕ) : period m (i+k) = period m i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ,← add_assoc,period_succ,ih]

theorem period_power (i : ℤ) (k : ℕ) :
    letter m (i + 3*k) = period m i ^ k * letter m i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : letter m (i+3*k+3) = period m i * letter m (i+3*k) := by
      have ht : period m (i+3*k) = period m i := by
        simpa using period_shift (m := m) i (3*k)
      rw [period] at ht
      exact mul_inv_eq_iff_eq_mul.mp ht
    rw [show i+3*((k+1:ℕ):ℤ) = i+3*k+3 by omega,h,ih,pow_succ',mul_assoc]

theorem period_order (i : ℤ) : period m i ^ m = 1 := by
  apply mul_right_cancel (b := letter m i)
  rw [← period_power,one_mul]
  exact residue (Int.add_modEq_left_iff.mpr (dvd_mul_left _ _))

theorem period_commute (i j : ℤ) (he : period m (j-1) = period m i)
    (hf : period m j = period m i) : Commute (period m i) (delta m j) := by
  have h := delta_three (m := m) j
  rw [delta,delta,show j+3-1=j-1+3 by omega] at h
  have h₁ := mul_inv_eq_iff_eq_mul.mp (show letter m (j+3)*(letter m j)⁻¹ = period m i from hf)
  have h₂ := mul_inv_eq_iff_eq_mul.mp (show letter m (j-1+3)*(letter m (j-1))⁻¹ = period m i from he)
  rw [h₁,h₂,mul_inv_rev,← mul_assoc,mul_inv_eq_iff_eq_mul,mul_assoc] at h
  exact h

end RegularDissection.Tri.Columns
