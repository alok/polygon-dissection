import RegularDissection.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace RegularDissection

/-- If the quotient is odd, the full factor of four divides the number of parts. -/
theorem divides_four_cases {n k : ℕ} (h : k ∣ 4 * n) :
    k ∣ 2 * n ∨ ∃ a b : ℕ, n = a * b ∧ k = 4 * a ∧ Odd b := by
  obtain ⟨b, hb⟩ := h
  rcases Nat.even_or_odd b with ⟨t, ht⟩ | ho
  · rw [ht, Nat.mul_add] at hb
    exact .inl ⟨t, by omega⟩
  have hc : Nat.Coprime 4 b := ho.coprime_two_left.pow_left 2
  have h4 : 4 ∣ k := hc.dvd_of_dvd_mul_right ⟨n, hb.symm⟩
  obtain ⟨a, rfl⟩ := h4
  rw [Nat.mul_assoc] at hb
  exact .inr ⟨a, b, by omega, rfl, ho⟩

/-- Only multiples of the number of sides occur for odd polygons. -/
theorem sides_divide_twice_cases {n k : ℕ} (h : n ∣ 2 * k) :
    (∃ a m : ℕ, n = 2 * a ∧ k = a * m) ∨ (Odd n ∧ n ∣ k) := by
  rcases Nat.even_or_odd n with ⟨a, ha⟩ | ho
  · obtain ⟨m, hm⟩ := h
    rw [ha, Nat.add_mul] at hm
    exact .inl ⟨a, m, by omega, by omega⟩
  exact .inr ⟨ho, ho.coprime_two_right.dvd_of_dvd_mul_left h⟩

/-- An exact reduction. The even case, the equilateral triangle, and the
remaining odd polygons can use unrelated constructions. -/
theorem sides_divide_twice_iff : SidesDivideTwice ↔
    (∀ a m : ℕ, 2 ≤ a → 1 ≤ m → CanDissect (2 * a) (a * m)) ∧
    (∀ m : ℕ, 1 ≤ m → CanDissect 3 (3 * m)) ∧
    (∀ n m : ℕ, 5 ≤ n → Odd n → 1 ≤ m → CanDissect n (n * m)) := by
  constructor
  · intro h
    refine ⟨fun a m ha hm => h _ _ (by omega) ?_ ⟨m, (Nat.mul_assoc 2 a m).symm⟩,
      fun m hm => h _ _ (by omega) (by omega) (dvd_mul_of_dvd_right (dvd_mul_right 3 m) 2),
      fun n m hn _ hm => h _ _ (by omega) ?_ (dvd_mul_of_dvd_right (dvd_mul_right n m) 2)⟩
    · exact ha.trans (Nat.le_mul_of_pos_right a hm)
    · exact (show 2 ≤ n by omega).trans (Nat.le_mul_of_pos_right n hm)
  rintro ⟨he, ht, ho⟩ n k hn hk h
  rcases sides_divide_twice_cases h with ⟨a, m, rfl, rfl⟩ | ⟨hn', m, rfl⟩
  · exact he a m (by omega) (Nat.pos_of_mul_pos_left (by omega : 0 < a * m))
  have hm : 1 ≤ m := Nat.pos_of_mul_pos_left (by omega : 0 < n * m)
  by_cases h3 : n = 3
  · subst n
    exact ht m hm
  exact ho n m (by obtain ⟨t, ht⟩ := hn'; omega) hn' hm

end RegularDissection
