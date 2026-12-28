import RegularDissection.OscThreshold28
namespace RegularDissection.Threshold

/-- Only the actual high-ratio instance needs a threshold. Neither the
    common divisor nor the lower estimate is used on that side. -/
theorem by_size {M N K : ℕ} (low : lowerBand M)
    (n : 3 ≤ N) (k : 2 ≤ K)
    (small : (¬ N ∣ 2*K) → halfOdd K < 11*N → M ≤ Nat.gcd N K)
    (big : (¬ N ∣ 2*K) → 11*N ≤ halfOdd K →
      ∃ B d, upperBand B d ∧ B ≤ N ∧ d*(K-2*N) ≤ N^3) : CanDissect N K := by
  by_cases h : N ∣ 2*K
  · exact sides_divide_twice _ _ n k h
  rcases lt_or_ge (halfOdd K) (11*N) with l|u
  · exact low _ _ n k (reduced n h) (small h l) l
  obtain ⟨_,_,t,a,b⟩ := big h u
  exact t N K a n k u (reduced n h) b

theorem late {M k a r : ℕ} (low : lowerBand M) (lo : M ≤ a)
    (early : ∀ n : ℕ, 0 < n → n < r → n ∣ 2*k)
    (hi : ∀ t, 0 < t → a ≤ t → 11*(r*t) ≤ halfOdd (k*t) →
      ∃ B d, upperBand B d ∧ B ≤ r*t ∧ d*(k-2*r) ≤ r^3*t^2) : Scale k a := by
  intro n t hN hK ht
  apply by_size low hN hK
  · intro _ _
    exact (lo.trans ht).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
      (Nat.dvd_gcd (dvd_mul_left _ _) (dvd_mul_left _ _)))
  intro h e
  have hn : r ≤ n := by
    by_contra! b
    have pn : 0 < n := Nat.pos_of_ne_zero (by intro w; rw [w,zero_mul] at hN; omega)
    apply h
    rw [← mul_assoc]
    exact Nat.mul_dvd_mul_right (early _ pn b) t
  have le := Nat.mul_le_mul_right t hn
  obtain ⟨B,d,u,w,p⟩ := hi t (Nat.pos_of_ne_zero (by intro w; rw [w,mul_zero] at hN; omega)) ht ((Nat.mul_le_mul_left 11 le).trans e)
  exact ⟨B,d,u,w.trans le,grow p hn le_rfl⟩

theorem missing {k : ℕ} (hk : 0 < k) : ∃ n : ℕ, 0 < n ∧ ¬ n ∣ 2*k := by
  exact ⟨2*k+1,by omega,fun h => by have := Nat.le_of_dvd (by omega : 0 < 2*k) h; omega⟩

noncomputable def firstMiss (k : ℕ) (hk : 0 < k) := Nat.find (missing hk)

theorem before {k : ℕ} (hk : 0 < k) : ∀ n : ℕ, 0 < n → n < firstMiss k hk → n ∣ 2*k := by
  intro n h l
  exact of_not_not fun b => Nat.find_min (missing hk) l ⟨h,b⟩

theorem scale_first_miss {k a M : ℕ} (hk : 0 < k) (low : lowerBand M) (lo : M ≤ a)
    (hi : 11*firstMiss k hk ≤ halfOdd k →
      ∃ B d, upperBand B d ∧ B ≤ firstMiss k hk*a ∧
        d*(k-2*firstMiss k hk) ≤ (firstMiss k hk)^3*a^2) : Scale k a := by
  apply late low lo (before hk)
  intro t tpos ht large
  rw [← mul_assoc] at large
  obtain ⟨B,d,u,w,p⟩ := hi (Nat.le_of_mul_le_mul_right (large.trans (halfOdd_mul _ _)) tpos)
  exact ⟨B,d,u,w.trans (Nat.mul_le_mul_left _ ht),p.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))⟩

end RegularDissection.Threshold
