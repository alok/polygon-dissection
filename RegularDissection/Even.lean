import RegularDissection.PairRows
import RegularDissection.Remaining

/-! The second sufficient condition for all even polygons.
Only odd polygons with an integral multiple of the number of sides remain. -/

namespace RegularDissection

theorem even_sides {n k : ℕ} (hn : 3 ≤ n) (he : Even n) (hk : 2 ≤ k) (hd : n ∣ 2 * k) :
    CanDissect n k := by
  obtain ⟨a,rfl⟩ := he
  rw [← two_mul] at hn hd ⊢
  obtain ⟨t,rfl⟩ := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd
  exact even_parts (by omega) (Nat.pos_of_mul_pos_left (by omega : 0 < a*t))

theorem odd_multiples_remaining : SidesDivideTwice ↔
    ∀ n m : ℕ, 3 ≤ n → Odd n → 3 ≤ m → CanDissect n (n * m) := by
  constructor
  · intro h n m hn _ hm
    exact (sides_divide_twice_remaining.mp h).1 n m hn hm
  intro h
  refine sides_divide_twice_remaining.mpr ⟨?_,fun a m ha hm _ => even_parts ha (by omega)⟩
  intro n m hn hm
  rcases Nat.even_or_odd n with he | ho
  · exact even_sides hn he ((show 2 ≤ n by omega).trans (Nat.le_mul_of_pos_right _ (by omega)))
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  exact h n m hn ho hm

end RegularDissection
