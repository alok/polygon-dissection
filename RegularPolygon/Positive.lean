import RegularPolygon.Similarity
import RegularDissection.DividesFourSides
import RegularDissection.SidesDivideTwice
import RegularDissection.SixTen
import RegularDissection.SixSixteen
import RegularDissection.SquareAll
import RegularDissection.HexSquareFactor

/-! Sufficient conditions for congruent dissections of a regular polygon.
All conclusions use the same predicate as the similarity theorem. -/
namespace RegularPolygon
open OddFour (polygon)

theorem canDivide_iff_canDissect (n k : ℕ) :
    CanDivide (polygon n) k ↔ RegularDissection.CanDissect n k := Iff.rfl

theorem divides_four_sides {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (h : k ∣ 4*n) :
    CanDivide (polygon n) k :=
  RegularDissection.divides_four_sides n k hn hk h

theorem sides_divide_twice {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (h : n ∣ 2*k) :
    CanDivide (polygon n) k :=
  RegularDissection.sides_divide_twice n k hn hk h

theorem six_ten (t : ℕ) (ht : 0 < t) : CanDivide (polygon (6*t)) (10*t) :=
  RegularDissection.six_ten t ht

theorem six_sixteen (t : ℕ) (ht : 0 < t) : CanDivide (polygon (6*t)) (16*t) :=
  RegularDissection.six_sixteen t ht

theorem square_all {k : ℕ} (hk : 0 < k) : CanDivide (polygon 4) k :=
  RegularDissection.square_all hk

theorem hex_known {k : ℕ} (hk : 2 ≤ k)
    (h : 2 ∣ k ∨ 3 ∣ k ∨ k = 5 ∨ k = 7 ∨ ∃ p, 2 ≤ p ∧ p^2 ∣ k) :
    CanDivide (polygon 6) k :=
  RegularDissection.hex_known hk h

private theorem ratio {n k m : ℕ} (hn : 3 ≤ n) (he : Even n)
    (hm : m = 5 ∨ m = 8) (h : 3*k = m*n) : CanDivide (polygon n) k := by
  obtain ⟨a,ha⟩ := he
  let t := a / 3
  rcases hm with rfl | rfl
  · have h₁ : n = 6*t := by unfold t; omega
    have h₂ : k = 10*t := by omega
    rw [h₁,h₂]
    exact six_ten t (by omega)
  · have h₁ : n = 6*t := by unfold t; omega
    have h₂ : k = 16*t := by omega
    rw [h₁,h₂]
    exact six_sixteen t (by omega)

/-- Thirds up to a ratio of three, with the case 7/3 left open by this proof.
Only the two ratios 5/3 and 8/3 require the parity assumption. -/
theorem thirds_to_three {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hd : n ∣ 3*k) (hu : k ≤ 3*n) (h7 : 3*k ≠ 7*n)
    (he : 3*k = 5*n ∨ 3*k = 8*n → Even n) : CanDivide (polygon n) k := by
  obtain ⟨q,hq⟩ := hd
  have hl : 1 ≤ q := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hq; omega)
  have hh : q ≤ 9 := Nat.le_of_mul_le_mul_left (by rw [← hq]; omega) (by omega : 0 < n)
  interval_cases q
  · exact divides_four_sides hn hk ⟨12,by omega⟩
  · exact divides_four_sides hn hk ⟨6,by omega⟩
  · exact divides_four_sides hn hk ⟨4,by omega⟩
  · exact divides_four_sides hn hk ⟨3,by omega⟩
  · exact ratio (m:=5) hn (he (Or.inl (by omega))) (Or.inl rfl) (by omega)
  · exact divides_four_sides hn hk ⟨2,by omega⟩
  · omega
  · exact ratio (m:=8) hn (he (Or.inr (by omega))) (Or.inr rfl) (by omega)
  · exact sides_divide_twice hn hk ⟨6,by omega⟩

/-- Every even n admits all the dissection counts k with n dividing 6k
and k dividing 8n. -/
theorem sixths_of_eight {n k : ℕ} (hn : 3 ≤ n) (he : Even n) (hk : 2 ≤ k)
    (hd : n ∣ 6*k) (hu : k ∣ 8*n) : CanDivide (polygon n) k := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hd
  have h : a*b = 48 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
    calc
      n*(a*b) = (n*b)*a := by ring
      _ = 6*(k*a) := by rw [← hb]; ring
      _ = n*48 := by rw [← ha]; ring
  have ha' : a ∣ 48 := ⟨b,h.symm⟩
  have hsmall : a < 49 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) ha')
  have test : ∀ i : Fin 49, i.val ∣ 48 → i.val % 2 = 0 ∨ i.val = 1 ∨ i.val = 3 := by
    decide
  have casesA : a % 2 = 0 ∨ a = 1 ∨ a = 3 := test ⟨a,hsmall⟩ ha'
  rcases casesA with h2 | h1 | h3
  · have e : a = 2*(a/2) := by omega
    rw [e,← mul_assoc,mul_right_comm] at ha
    exact divides_four_sides hn hk ⟨a/2,by omega⟩
  · rw [h1] at ha
    exact sides_divide_twice hn hk ⟨16,by omega⟩
  · rw [h3] at ha
    exact ratio (m:=8) hn he (Or.inr rfl) (by omega)

end RegularPolygon
