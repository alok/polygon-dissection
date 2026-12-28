import RegularDissection.BurstScale28

namespace RegularDissection.Threshold

def vertexCap (N K : ℕ) := (76*(halfOdd K-N) + 152*N^2)^2 ≤ N^5

/-- Squared form of the vertex estimate. A weighted Cauchy inequality
    permits 61/9 in place of 7 in the sufficient condition. -/
theorem radius {d t : ℕ} (ht : 98304 ≤ t) (hd : (61*d)^2 ≤ 81*t^3) :
    (76*d+1368*t)^2 ≤ 243*t^3 := by
  have k : 98304*t^2 ≤ t^3 := by
    exact (Nat.mul_le_mul_right (t^2) ht).trans (le_of_eq (by ring))
  have q : 180*d*t ≤ 2*d^2 + 4050*t^2 := by
    have e : 2*(d:ℤ)^2 + 4050*(t:ℤ)^2 ≥ 180*(d:ℤ)*(t:ℤ) := by
      nlinarith only [sq_nonneg ((d:ℤ) - 45*(t:ℤ))]
    exact_mod_cast e
  nlinarith only [k,hd,q,Nat.zero_le (t^3)]

theorem vertex_scale {n k t : ℕ} (hn : 3 ≤ n) (ht : 98304 ≤ t)
    (fit : (61*(halfOdd k-3))^2 ≤ 81*t^3) :
    vertexCap (n*t) (k*t) := by
  let N := n*t
  let L := 76*(halfOdd (k*t)-N)+152*N^2
  let d := halfOdd k-3
  have h : 3*t ≤ N := Nat.mul_le_mul_right t hn
  have gap : halfOdd (k*t)-N ≤ d*t := by
    unfold d
    rw [Nat.sub_mul]
    have := halfOdd_mul k t
    omega
  have b : L*(9*t) ≤ (76*d+1368*t)*N^2 := by
    unfold L
    calc
      _ ≤ (76*(d*t)+152*N^2)*(9*t) := Nat.mul_le_mul_right _
        (Nat.add_le_add (Nat.mul_le_mul_left _ gap) le_rfl)
      _ = 76*d*(3*t)^2+1368*t*N^2 := by ring
      _ ≤ _ := by
        rw [add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) le_rfl
  have hp : 0 < 9*t := by omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
  change L^2 * _ ≤ N^5 * _
  calc
    _ = (L*(9*t))^2 := (mul_pow _ _ _).symm
    _ ≤ ((76*d+1368*t)*N^2)^2 := Nat.pow_le_pow_left b _
    _ ≤ 243*t^3*(N^2)^2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (radius ht fit)
    _ = 3*t*(N^4*(9*t)^2) := by ring
    _ ≤ N*(N^4*(9*t)^2) := Nat.mul_le_mul_right _ h
    _ = _ := by ring

end RegularDissection.Threshold
