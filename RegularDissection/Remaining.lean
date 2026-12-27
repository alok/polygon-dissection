import RegularDissection.Divisors
import RegularDissection.Four

/-! The two sufficient conditions have separate remaining obligations. -/
namespace RegularDissection

theorem divides_four_remaining : DividesFourSides ↔
    ∀ a b : ℕ, 2 ≤ a → 3 ≤ b → Odd b → CanDissect (a * b) (4 * a) := by
  rw [divides_four_sides_iff]
  exact ⟨fun h => h.2.2, fun h =>
    ⟨fun _ _ hn _ hk => divides_twice_sides hn hk, fun _ hn => four_times_sides hn, h⟩⟩

/-- Integral multiples, and only the odd half-integral multiples of even polygons.
The first two integral multiples and the first half-multiple have already been constructed. -/
theorem sides_divide_twice_remaining : SidesDivideTwice ↔
    (∀ n m : ℕ, 3 ≤ n → 3 ≤ m → CanDissect n (n * m)) ∧
    (∀ a m : ℕ, 2 ≤ a → 3 ≤ m → Odd m → CanDissect (2 * a) (a * m)) := by
  constructor
  · intro h
    refine ⟨fun n m hn hm => h _ _ hn ?_ (dvd_mul_of_dvd_right (dvd_mul_right n m) 2),
      fun a m ha hm _ => sides_divide_twice_iff.mp h |>.1 a m ha (by omega)⟩
    exact (show 2 ≤ n by omega).trans (Nat.le_mul_of_pos_right n (by omega))
  rintro ⟨hall, hodd⟩
  have h (n m : ℕ) (hn : 3 ≤ n) (hm : 1 ≤ m) : CanDissect n (n * m) := by
    by_cases h₃ : 3 ≤ m
    · exact hall _ _ hn h₃
    rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
    · simpa using central_parts hn
    · rw [mul_comm]; exact twice_sides hn
  refine sides_divide_twice_iff.mpr
    ⟨?_, fun m hm => h 3 m le_rfl hm, fun n m hn _ hm => h n m (by omega) hm⟩
  intro a m ha hm
  rcases Nat.even_or_odd m with ⟨t,ht⟩ | ho
  · rw [ht, ← two_mul, mul_left_comm, ← mul_assoc]
    exact h _ t (by omega) (by omega)
  by_cases h₁ : m = 1
  · subst m
    rw [mul_one]
    exact divides_sides (by omega) (dvd_mul_left _ _)
  exact hodd _ _ ha (by obtain ⟨t,ht⟩ := ho; omega) ho

end RegularDissection
