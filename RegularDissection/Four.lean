import RegularDissection.Reduction
import RegularDissection.FromMatching

namespace RegularDissection

theorem four_iff (n : ℕ) : CanDissect n 4 ↔ OddFour.Four n := Iff.rfl

/-- The old odd-polygon theorem discharges a = 1. The midpoint construction
at b = 1 and the odd-quotient construction at b ≥ 3 remain independent. -/
theorem divides_four_sides_iff : DividesFourSides ↔
    (∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ∣ 2 * n → CanDissect n k) ∧
    (∀ n : ℕ, 3 ≤ n → CanDissect n (4 * n)) ∧
    (∀ a b : ℕ, 2 ≤ a → 3 ≤ b → Odd b → CanDissect (a * b) (4 * a)) := by
  constructor
  · intro h
    refine ⟨fun n k hn hk hd => h n k hn hk (hd.trans ⟨2, by omega⟩),
      fun n hn => h n _ hn (by omega) dvd_rfl, fun a b ha hb _ => h _ _ ?_ (by omega)
        ⟨b, (Nat.mul_assoc 4 a b).symm⟩⟩
    exact hb.trans (Nat.le_mul_of_pos_left b (by omega))
  rintro ⟨hs, hm, hg⟩ n k hn hk h
  rcases divides_four_cases h with hd | ⟨a, b, rfl, rfl, ho⟩
  · exact hs _ _ hn hk hd
  by_cases ha : a = 1
  · subst a
    simp only [Nat.one_mul, Nat.mul_one] at hn ⊢
    exact odd_four_from_matching hn ho
  by_cases hb : b = 1
  · subst b
    simp only [Nat.mul_one] at hn ⊢
    exact hm _ hn
  exact hg _ _ (by omega) (by obtain ⟨t, ht⟩ := ho; omega) ho

end RegularDissection
