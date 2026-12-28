import RegularDissection.OscCost28

namespace RegularDissection.Frame.Central.Schedule

/-- R is the initial supremum times the first displacement area.
    The linear term in C pays for all intervening boundaries. -/
theorem close {e U R L C u Q T P V l : ℝ}
    (nn : 0 ≤ R) (cn : 0 ≤ C) (ln : 0 ≤ L) (un : 0 ≤ u) (qn : 0 ≤ Q)
    (small : e ≤ 0.00007) (fine : u ≤ e*Q)
    (cost : P ≤ R+7*C) (mass : l ≤ L)
    (oscill : T ≤ U*Q + (160000/9801)*P*u)
    (out : V ≤ (10000/9801)*(T + 4.02*u*l))
    (limit : 1.03*(U+e*(17*R+4.02*L)) ≤ C) : V ≤ C*Q := by
  have a : (160000/9801)*P*u ≤ 17*(R+7*C)*(e*Q) := by
    calc
      _ ≤ (160000/9801)*(R+7*C)*u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost (by norm_num)) un
      _ ≤ 17*(R+7*C)*u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
          (by positivity)) un
      _ ≤ _ := mul_le_mul_of_nonneg_left fine (by positivity)
  have b := (mul_le_mul_of_nonneg_left mass un).trans (mul_le_mul_of_nonneg_right fine ln)
  have c := mul_le_mul_of_nonneg_right small (mul_nonneg cn qn)
  linarith only [oscill,out,a,b,c,mul_le_mul_of_nonneg_right limit qn,mul_nonneg cn qn]

end RegularDissection.Frame.Central.Schedule
