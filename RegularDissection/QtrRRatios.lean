import RegularDissection.QtrROdd

noncomputable section
open scoped Classical
namespace RegularDissection.Quarter


/-- The 4 branch need not contain the prime 2 in the common factor. -/
def casesFor (g q : ℕ) :=
  q=4 ∨ 2 ∣ g ∧ (q=3 ∨ q=5 ∧ ¬5∣g ∨ q=6 ∧ ¬3∣g)

theorem totient_cases {g q : ℕ} (hg : 0<g) (he : 2 ∣ g) (hq : 3 ≤ q) :
    (q*g).totient ≤ 4*g.totient ↔ casesFor g q := by
  constructor
  · intro hf
    have h := Progressions.Skew.at_most_four he hg (show 0<q by omega) hf
    unfold casesFor
    omega
  have h₃ : (3*g).totient ≤ 3*g.totient := by
    by_cases hd : 3 ∣ g
    · exact (Nat.totient_mul_of_dvd hd).le
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hd]
    omega
  rintro (rfl|⟨_,rfl|⟨rfl,h5⟩|⟨rfl,h6⟩⟩)
  · rw [show 4*g=2*(2*g) by ring,Nat.totient_mul_of_dvd (dvd_mul_right 2 g),
      Nat.totient_mul_of_dvd he]
    omega
  · omega
  · rw [Nat.totient_mul_of_prime_of_not_dvd (show Nat.Prime 5 by decide) h5]
  rw [show 6*g=2*(3*g) by ring,Nat.totient_mul_of_dvd (dvd_mul_of_dvd_right he 3),
    Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three h6]
  omega

theorem four_denom {n k : ℕ} (hn : 0<n) (hd : n ∣ 4*k) (h : ¬ n ∣ 2*k) :
    n=4*n.gcd k ∧ (k/n.gcd k)%2=1 := by
  let g := n.gcd k
  have hg : 0 < g := Nat.gcd_pos_of_pos_left k hn
  have h₁ : g*(n/g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have h₂ : g*(k/g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hc : Nat.Coprime (n/g) (k/g) := Nat.coprime_div_gcd_div_gcd hg
  have h₃ : n/g ∣ 4 := by
    obtain ⟨j,hj⟩ := hd
    apply hc.dvd_of_dvd_mul_left
    refine ⟨j,Nat.eq_of_mul_eq_mul_left hg ?_⟩
    rw [← mul_assoc,← mul_assoc,h₁,h₂,mul_comm k,hj]
  have h₄ : n/g = 4 := by
    have hh := Nat.le_of_dvd (by decide : 0<4) h₃
    by_contra h'
    have hs : n/g=1 ∨ n/g=2 := by
      have hn0 : n/g ≠ 0 := fun e => by simp [e] at h₁;omega
      have hpos := Nat.pos_of_ne_zero hn0
      have hn3 : n/g ≠ 3 := fun e => by rw [e] at h₃;omega
      omega
    apply h
    rw [← h₁,← h₂]
    rcases hs with e|e
    · rw [e,mul_one]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [e,mul_comm g 2,← mul_assoc]
    exact dvd_mul_right _ _
  rw [h₄] at h₁ hc
  have ho : ¬2 ∣ k/g := by
    intro ha
    have := Nat.eq_one_of_dvd_coprimes hc (by decide : 2 ∣ 4) ha
    omega
  exact ⟨by rw [mul_comm];exact h₁.symm,show (k/g)%2=1 by omega⟩

end RegularDissection.Quarter
