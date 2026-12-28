import RegularDissection.ArcBound28

namespace RegularDissection.Threshold

/-- An input only below the large-ratio branch. -/
def lowerBand (M : ℕ) : Prop :=
  ∀ N K : ℕ, 3 ≤ N → 2 ≤ K → 3*Nat.gcd N K ≤ N →
    M ≤ Nat.gcd N K → halfOdd K < 11*N → CanDissect N K

/-- No coprimality hypothesis on the reduced data. -/
def upperBand (B d : ℕ) : Prop :=
  ∀ N K : ℕ, B ≤ N → 3 ≤ N → 2 ≤ K → 11*N ≤ halfOdd K →
    3*Nat.gcd N K ≤ N → d*(K-2*N) ≤ N^3 → CanDissect N K

theorem grow {d k a r t n : ℕ} (fit : d*(k-2*r) ≤ r^3*a^2)
    (hn : r ≤ n) (ht : a ≤ t) :
    d*(k*t-2*(n*t)) ≤ (n*t)^3 := by
  calc
    _ ≤ d*((k-2*r)*t) := by
      rw [Nat.sub_mul,← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hn)) _)
    _ = d*(k-2*r)*t := (mul_assoc _ _ _).symm
    _ ≤ n^3*t^2*t := Nat.mul_le_mul_right _ (fit.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_left ht _)))
    _ = _ := by ring

theorem half_lower {K : ℕ} : K ≤ 2*halfOdd K := by
  have a := Nat.mul_le_mul_right (halfOdd K)
    (Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_left 2 K))
  rwa [mul_comm (Nat.gcd 2 K),halfOdd,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)] at a

/-- A sharp cutoff at B is required only for small n. The common divisor
    is used only below ratio eleven. -/
theorem scaled {M B d k a r : ℕ} (low : lowerBand M) (high : upperBand B d)
    (early : ∀ n : ℕ, 0 < n → n < r → n ∣ 2*k)
    (lo : M ≤ a) (hi : B ≤ r*a) (fit : d*(k-2*r) ≤ r^3*a^2) : Scale k a := by
  intro n t hN hK ht
  by_cases h : n*t ∣ 2*(k*t)
  · exact sides_divide_twice _ _ hN hK h
  have hn : r ≤ n := by
    by_contra! b
    have pn : 0 < n := Nat.pos_of_ne_zero (by intro w; rw [w,zero_mul] at hN; omega)
    apply h
    rw [← mul_assoc]
    exact Nat.mul_dvd_mul_right (early _ pn b) t
  have e := reduced hN h
  rcases lt_or_ge (halfOdd (k*t)) (11*(n*t)) with small|large
  · have tg : t ≤ Nat.gcd (n*t) (k*t) := Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd (dvd_mul_left _ _) (dvd_mul_left _ _))
    exact low _ _ hN hK e ((lo.trans ht).trans tg) small
  exact high _ _ (hi.trans (Nat.mul_le_mul hn ht)) hN hK large e (grow fit hn ht)

theorem all_scales {M B d k a : ℕ} (low : lowerBand M) (high : upperBand B d)
    (lo : M ≤ a) (hi : B ≤ 3*a) (fit : d*(k-6) ≤ 27*a^2) : Scale k a := by
  refine scaled low high ?_ lo hi fit
  intro n hn h
  rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
  · exact one_dvd _
  · exact dvd_mul_right _ _

end RegularDissection.Threshold
