import RegularDissection.BurstJoin28

namespace RegularDissection.Threshold

/-- The latest two-ring estimate is used only on its actual interval.
    The larger values of N use the older estimate verbatim. -/
theorem mean_upper (old : upperBand 393216 256)
    (single : ∀ N K : ℕ, 294912 ≤ N → N < 393216 → 11*N ≤ halfOdd K →
      3*Nat.gcd N K ≤ N → vertexCap N K → CanDissect N K)
    (double : ∀ N K : ℕ, 294912 ≤ N → N < 393216 → 3*Nat.gcd N K ≤ N →
      5*N^2 < K-2*N → 1024*(K-2*N) ≤ N^3 → CanDissect N K) :
    upperBand 294912 1024 := by
  intro N K b hN hK hi g fit
  rcases lt_or_ge N 393216 with t|t
  · rcases le_or_gt (K-2*N) (5*N^2) with p|p
    · exact single N K b t hi g (bridge_vertex b p)
    · exact double N K b t g p fit
  exact old _ _ t hN hK hi g (by omega)

theorem joint {N K : ℕ} (l : lowerBand 98304) (h : upperBand 294912 1024)
    (b : 294912 ≤ N) (k : 2 ≤ K)
    (g : 98304 ≤ Nat.gcd N K ∨ 11*N ≤ halfOdd K)
    (fit : K ≤ 2*N + N^3/1024) : CanDissect N K := by
  have n : 3 ≤ N := by omega
  by_cases t : N ∣ 2*K
  · exact sides_divide_twice _ _ n k t
  rcases lt_or_ge (halfOdd K) (11*N) with p|p
  · exact l _ _ n k (reduced n t) (by omega) p
  exact h N K b n k p (reduced n t) (by omega)

theorem uniform_first {k : ℕ} (l : lowerBand 98304) (h : upperBand 294912 1024)
    (fit : k ≤ 254803974) : Scale k 98304 :=
  first_scale l h le_rfl (by norm_num; omega)

theorem third_first {k : ℕ} (l : lowerBand 98304) (h : upperBand 393216 256)
    (three : 3 ∣ k) (fit : k ≤ 2415919112) : Scale k 98304 := by
  refine scaled (r:=4) l h ?_ le_rfl (by decide) (by norm_num; omega)
  intro n hn b
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl
  · exact one_dvd _
  · exact dvd_mul_right _ _
  exact dvd_mul_of_dvd_right three _

end RegularDissection.Threshold
