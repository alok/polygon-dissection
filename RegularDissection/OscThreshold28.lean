import RegularDissection.BurstMean28

namespace RegularDissection.Threshold

/-- The actual lower cutoff is only needed on the large-ratio side
    when the gcd test has failed. -/
theorem threshold_join {M B d N K : ℕ}
    (low : lowerBand M) (high : upperBand B d) (link : B ≤ 3*M)
    (n : 3 ≤ N) (k : 2 ≤ K)
    (g : M ≤ Nat.gcd N K ∨ B ≤ N ∧ 11*N ≤ halfOdd K)
    (fit : 11*N ≤ halfOdd K → d*(K-2*N) ≤ N^3) : CanDissect N K := by
  by_cases h : N ∣ 2*K
  · exact sides_divide_twice _ _ n k h
  have r := reduced n h
  rcases lt_or_ge (halfOdd K) (11*N) with l|u
  · exact low _ _ n k r (by omega) l
  exact high _ _ (by omega) n k u r (fit u)

/-- The 196608--294912 portion is the only new upper-band input. -/
theorem endpoint_upper (old : upperBand 294912 1024)
    (single : ∀ N K : ℕ, 196608 ≤ N → N < 294912 → 11*N ≤ halfOdd K →
      3*Nat.gcd N K ≤ N → K-2*N ≤ 4*N^2 → CanDissect N K)
    (double : ∀ N K : ℕ, 196608 ≤ N → N < 294912 → 3*Nat.gcd N K ≤ N →
      4*N^2 < K-2*N → 4096*(K-2*N) ≤ N^3 → CanDissect N K) :
    upperBand 196608 4096 := by
  intro N K b hN hK hi r fit
  rcases lt_or_ge N 294912 with t|t
  · rcases le_or_gt (K-2*N) (4*N^2) with p|p
    · exact single N K b t hi r p
    exact double N K b t r p fit
  exact old _ _ t hN hK hi r (by omega)

theorem common_divisor {N K : ℕ} (low : lowerBand 65536) (high : upperBand 196608 4096)
    (n : 3 ≤ N) (k : 2 ≤ K) (g : 65536 ≤ Nat.gcd N K)
    (fit : 4096*(K-2*N) ≤ N^3) : CanDissect N K :=
  threshold_join low high (by decide) n k (.inl g) (fun _ => fit)

theorem endpoint_scale {k a : ℕ} (low : lowerBand 65536) (high : upperBand 196608 4096)
    (ha : 65536 ≤ a) (hk : 4096*(k-6) ≤ 27*a^2) : Scale k a :=
  all_scales low high ha (by omega) hk

theorem endpoint_first {k : ℕ} (low : lowerBand 65536) (high : upperBand 196608 4096)
    (fit : k ≤ 28311558) : Scale k 65536 :=
  endpoint_scale low high le_rfl (by norm_num; omega)

end RegularDissection.Threshold
