import RegularDissection.OscChoose28

namespace RegularDissection.Threshold

/-- Only the part between the two cubic bounds needs the wider block estimate. -/
theorem upper32 (old : upperBand 98304 256)
    (far : upperBand 983040 32)
    (blocks : ∀ N K : ℕ, 98304 ≤ N → N < 983040 → 11*N ≤ halfOdd K →
      3*Nat.gcd N K ≤ N → N^3 < 256*(K-2*N) → 32*(K-2*N) ≤ N^3 → CanDissect N K) :
    upperBand 98304 32 := by
  intro N K b n k large red cap
  by_cases near : 256*(K-2*N) ≤ N^3
  · exact old _ _ b n k large red near
  rcases lt_or_ge N 983040 with a|a
  · exact blocks N K b a large red (lt_of_not_ge near) cap
  exact far _ _ a n k large red cap

theorem common32 {N K : ℕ} (low : lowerBand 32768) (high : upperBand 98304 32)
    (n : 3 ≤ N) (k : 2 ≤ K) (g : 32768 ≤ Nat.gcd N K ∨ 98304 ≤ N ∧ 11*N ≤ halfOdd K)
    (cap : 32*(K-2*N) ≤ N^3) : CanDissect N K :=
  threshold_join low high (by decide) n k g (fun _ => cap)

/-- This conclusion uses no low-ratio input at all. -/
theorem high32 {N K : ℕ} (high : upperBand 98304 32)
    (n : 98304 ≤ N) (k : 22*N ≤ K ∨ Odd K ∧ 11*N ≤ K)
    (cap : K ≤ 2*N+N^3/32) : CanDissect N K := by
  have h : 11*N ≤ halfOdd K := by
    rcases k with hk|⟨⟨i,rfl⟩,hk⟩
    · have := half_lower (K:=K)
      omega
    have d : Nat.gcd 2 (2*i+1)=1 := by
      have a := Nat.gcd_dvd_left 2 (2*i+1)
      have b := Nat.gcd_dvd_right 2 (2*i+1)
      have c := Nat.le_of_dvd (by decide : 0 < 2) a
      rcases (show Nat.gcd 2 (2*i+1)=0 ∨ Nat.gcd 2 (2*i+1)=1 ∨
        Nat.gcd 2 (2*i+1)=2 by omega) with e|e|e <;> rw [e] at a b <;> omega
    simpa only [halfOdd,d,Nat.div_one] using hk
  by_cases div : N ∣ 2*K
  · exact sides_divide_twice _ _ (by omega) (by omega) div
  exact high _ _ n (by omega) (by omega) h (reduced (by omega) div) (by omega)

theorem uniform905 {k : ℕ} (low : lowerBand 32768) (high : upperBand 98304 32)
    (fit : k ≤ 905969670) : Scale k 32768 :=
  all_scales low high le_rfl (by decide) (by norm_num; omega)

end RegularDissection.Threshold
