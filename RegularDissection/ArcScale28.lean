import RegularDissection.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RegularDissection.Threshold

/-- Integer version of the two branches of the upper range. -/
def halfOdd (k : ℕ) := k / Nat.gcd 2 k
def smallCap (N K : ℕ) := 15376*(halfOdd K-N)^2 ≤ N^5
def largeCap (N K : ℕ) := K ≤ 2*N + N^3/3
def inRange (N K : ℕ) :=
  (N < 2^28 → smallCap N K) ∧ (2^28 ≤ N → largeCap N K)

theorem halfOdd_mul (k t : ℕ) : halfOdd (k*t) ≤ halfOdd k * t := by
  have g (v : ℕ) : Nat.gcd 2 v = 1 ∨ Nat.gcd 2 v = 2 :=
    (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_left 2 v)
  have e : halfOdd k * Nat.gcd 2 k = k := Nat.div_mul_cancel (Nat.gcd_dvd_right 2 k)
  rcases g k with h|h
  · rw [h,mul_one] at e
    rw [e]
    exact Nat.div_le_self _ _
  · have a : 2 ∣ k*t := dvd_mul_of_dvd_left (h ▸ Nat.gcd_dvd_right 2 k) _
    have q : Nat.gcd 2 (k*t) = 2 :=
      Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd dvd_rfl a)
    rw [h] at e
    unfold halfOdd at *
    rw [q]
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
    rw [Nat.div_mul_cancel a,mul_right_comm _ t 2,e]

theorem smallCap.large {N K : ℕ} (h : smallCap N K) : largeCap N K := by
  have b : K ≤ 2*halfOdd K := by
    have a := Nat.mul_le_mul_left (halfOdd K)
      (Nat.le_of_dvd (by decide : 0<2) (Nat.gcd_dvd_left 2 K))
    rw [show halfOdd K * Nat.gcd 2 K = K from Nat.div_mul_cancel (Nat.gcd_dvd_right 2 K),
      mul_comm] at a
    exact a
  let x := halfOdd K - N
  have p : N^5 ≤ N^6 := by
    rcases Nat.eq_zero_or_pos N with rfl|hp
    · decide
    exact Nat.pow_le_pow_right hp (by decide : 5 ≤ 6)
  have l : (6*x)^2 ≤ (N^3)^2 := by
    rw [mul_pow,← pow_mul]
    exact (Nat.mul_le_mul_right (x^2) (by decide : 6^2 ≤ 15376)).trans (h.trans p)
  have a : 6*x ≤ N^3 := by
    by_contra! e
    exact (not_lt_of_ge l) (Nat.pow_lt_pow_left e (by decide))
  unfold largeCap
  dsimp [x] at a
  omega

theorem small_scale {n k t r a : ℕ} (hn : r ≤ n) (ht : a ≤ t)
    (fit : 15376*(halfOdd k-r)^2 ≤ r^5*a^3) : smallCap (n*t) (k*t) := by
  have gap : halfOdd (k*t)-n*t ≤ (halfOdd k-r)*t := by
    rw [Nat.sub_mul]
    have := halfOdd_mul k t
    have := Nat.mul_le_mul_right t hn
    omega
  unfold smallCap
  calc
    _ ≤ 15376*((halfOdd k-r)*t)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left gap 2)
    _ = (15376*(halfOdd k-r)^2)*t^2 := by ring
    _ ≤ (n^5*t^3)*t^2 := Nat.mul_le_mul_right _ (fit.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_left ht _)))
    _ = _ := by ring

theorem large_scale {n k t r a : ℕ} (hn : r ≤ n) (ht : a ≤ t)
    (fit : 3*k ≤ 6*r+r^3*a^2) : largeCap (n*t) (k*t) := by
  have h := fit.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hn)
    (Nat.mul_le_mul (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_left ht _)))
  have h' : 3*(k*t) ≤ 6*(n*t)+(n*t)^3 := by
    simpa only [show 3*(k*t)=3*k*t by ring,show 6*(n*t)+(n*t)^3=(6*n+n^3*t^2)*t by ring]
      using Nat.mul_le_mul_right t h
  unfold largeCap
  omega

end RegularDissection.Threshold
