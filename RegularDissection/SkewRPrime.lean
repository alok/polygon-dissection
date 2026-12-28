import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith

namespace RegularDissection.Progressions.Skew
variable {p g q : ℕ}

theorem prime_growth (hg : 2 ∣ g) (hp : Nat.Prime p) :
    2*g.totient ≤ (p*g).totient ∧ (p-1)*g.totient ≤ (p*g).totient := by
  by_cases h : p ∣ g
  · rw [Nat.totient_mul_of_dvd h]
    exact ⟨Nat.mul_le_mul_right _ hp.two_le,Nat.mul_le_mul_right _ (by omega)⟩
  rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
  have := hp.two_le
  have : p ≠ 2 := fun he => h (he.symm ▸ hg)
  exact ⟨Nat.mul_le_mul_right _ (by omega),le_rfl⟩

theorem double_growth (hg : 2 ∣ g) (h0 : 0 < g) (hq : 1 < q) :
    2*g.totient ≤ (q*g).totient := by
  obtain ⟨p,hp,d,h⟩ := Nat.exists_prime_and_dvd hq.ne'
  rw [h,Nat.mul_assoc]
  have he : 2 ∣ d*g := dvd_mul_of_dvd_right hg d
  have ha : g.totient ≤ (d*g).totient := by
    have hd : 0 < d := Nat.pos_of_ne_zero (fun e => by simp [e] at h;omega)
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos hd h0))
      (Nat.totient_dvd_of_dvd (dvd_mul_left _ _))
  exact (Nat.mul_le_mul_left 2 ha).trans (prime_growth he hp).1

end RegularDissection.Progressions.Skew
