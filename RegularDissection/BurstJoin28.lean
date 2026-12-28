import RegularDissection.BurstVertex28

namespace RegularDissection.Threshold

/-- The one-ring geometry is needed only up to the joining point,
    including odd K. HalfOdd can simply be bounded by K here. -/
theorem bridge_vertex {N K : ℕ} (hN : 294912 ≤ N) (b : K-2*N ≤ 5*N^2) :
    vertexCap N K := by
  have hs : 76*N ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have k : halfOdd K ≤ K := Nat.div_le_self _ _
  have c : 76*(halfOdd K-N) + 152*N^2 ≤ 533*N^2 := by omega
  unfold vertexCap
  calc
    _ ≤ (533*N^2)^2 := Nat.pow_le_pow_left c _
    _ = 284089*N^4 := by ring
    _ ≤ N*N^4 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem join {d : ℕ}
    (single : ∀ N K : ℕ, 294912 ≤ N → 11*N ≤ halfOdd K →
      3*Nat.gcd N K ≤ N → vertexCap N K → CanDissect N K)
    (double : ∀ N K : ℕ, 294912 ≤ N → 3*Nat.gcd N K ≤ N →
      5*N^2 < K-2*N → d*(K-2*N) ≤ N^3 → CanDissect N K) :
    upperBand 294912 d := by
  intro N K hN _ _ hK g b
  rcases le_or_gt (K-2*N) (5*N^2) with small|large
  · exact single N K hN hK g (bridge_vertex hN small)
  exact double N K hN g large b

theorem first_scale {k a : ℕ} (l : lowerBand 98304) (h : upperBand 294912 1024)
    (floor : 98304 ≤ a) (fit : 1024*(k-6) ≤ 27*a^2) : Scale k a :=
  all_scales l h floor (by omega) fit

/-- This alternative does not use a double-ring estimate near the join. -/
theorem vertex_uniform {k a : ℕ} (low : lowerBand 98304)
    (single : ∀ N K : ℕ, 294912 ≤ N → 11*N ≤ halfOdd K →
      3*Nat.gcd N K ≤ N → vertexCap N K → CanDissect N K)
    (floor : 98304 ≤ a) (fit : (61*(halfOdd k-3))^2 ≤ 81*a^3) : Scale k a := by
  intro n t hN hK ht
  by_cases h : n*t ∣ 2*(k*t)
  · exact sides_divide_twice _ _ hN hK h
  have e := reduced hN h
  have tg : t ≤ Nat.gcd (n*t) (k*t) := Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd (dvd_mul_left _ _) (dvd_mul_left _ _))
  rcases lt_or_ge (halfOdd (k*t)) (11*(n*t)) with small|large
  · exact low _ _ hN hK e ((floor.trans ht).trans tg) small
  have hn : 3 ≤ n := by
    by_contra! b
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
    · simp at hN
    · exact h (by rw [one_mul]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    · exact h (by rw [← mul_assoc]; exact Nat.mul_dvd_mul_right (dvd_mul_right 2 k) t)
  exact single _ _ (by omega) large e
    (vertex_scale hn (floor.trans ht) (fit.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))))

end RegularDissection.Threshold
