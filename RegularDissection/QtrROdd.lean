import RegularDissection.SidesDivideTwice
import RegularDissection.Divisors
import RegularDissection.SkewRRatio

noncomputable section
open scoped Classical
namespace RegularDissection.Quarter


def hasOddFactor (g : ℕ) := ∃ d : ℕ, 3 ≤ d ∧ d%2=1 ∧ d ∣ g

theorem hasOddFactor.mul {g k : ℕ} (h : hasOddFactor g) (hd : g ∣ k) :
    hasOddFactor k := by
  obtain ⟨d,h₁,h₂,h₃⟩ := h
  exact ⟨d,h₁,h₂,h₃.trans hd⟩

theorem hasOddFactor.not_power {g : ℕ} (h : hasOddFactor g) (t : ℕ) : g ≠ 2^t := by
  obtain ⟨d,h₁,h₂,h₃⟩ := h
  rintro rfl
  obtain ⟨k,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h₃
  cases k with
  | zero => simp at he;omega
  | succ k => rw [pow_succ] at he;omega

theorem split_power {g : ℕ} (hg : 0<g) (h : ∀ t : ℕ, g ≠ 2^t) :
    ∃ t d : ℕ, 3 ≤ d ∧ d%2=1 ∧ g=2^t*d := by
  obtain ⟨t,d,hd,he⟩ := Nat.exists_eq_two_pow_mul_odd hg.ne'
  have h₀ : d ≠ 1 := fun h' => h t (by simpa [h'] using he)
  obtain ⟨j,hj⟩ := hd
  exact ⟨t,d,by omega,by omega,he⟩

theorem odd_factor_iff {g : ℕ} (hg : 0<g) :
    hasOddFactor g ↔ ∀ t : ℕ, g ≠ 2^t := by
  refine ⟨fun h => h.not_power,fun h => ?_⟩
  obtain ⟨t,d,h₁,h₂,he⟩ := split_power hg h
  exact ⟨d,h₁,h₂,by rw [he];exact dvd_mul_left _ _⟩

theorem through_gcd {g n k m : ℕ} (he : 2 ∣ g) (ho : hasOddFactor g)
    (hn : g ∣ n) (hk : k=g*m) (hm : m%2=1) (hn' : 0<n)
    (hf : n.totient ≤ 4*g.totient) :
    2 ∣ n.gcd k ∧ hasOddFactor (n.gcd k) ∧ (k/n.gcd k)%2=1 ∧
      n.totient ≤ 4*(n.gcd k).totient := by
  have hd : g ∣ n.gcd k := Nat.dvd_gcd hn ⟨m,hk⟩
  have hg := Nat.gcd_pos_of_pos_left k hn'
  have h₁ := Nat.le_of_dvd (Nat.totient_pos.mpr hg) (Nat.totient_dvd_of_dvd hd)
  refine ⟨he.trans hd,ho.mul hd,?_,by omega⟩
  obtain ⟨d,h⟩ := hd
  have gp : 0<g := Nat.pos_of_ne_zero fun e => by simp [e] at h;omega
  have h₂ : m=d*(k/n.gcd k) := Nat.eq_of_mul_eq_mul_left gp
    (by rw [← mul_assoc,← h,Nat.mul_div_cancel' (Nat.gcd_dvd_right n k),hk])
  by_contra h₃
  have h₄ : 2 ∣ m := h₂.symm ▸ dvd_mul_of_dvd_right (show 2 ∣ k/n.gcd k by omega) d
  omega

end RegularDissection.Quarter
