import Euler.TwelveNine
import RegularDissection.United27

/-! The original Euler criterion for all numbers of sides and at most
fourteen pieces. The only case left by the two radial tests is (12,9). -/
namespace RegularDissection.Euler396
open Quarter

theorem odd_prime {g : ℕ} :
    hasOddFactor g ↔ ∃ p : ℕ, p.Prime ∧ p%2=1 ∧ p ∣ g := by
  constructor
  · rintro ⟨d,hd,ho,hg⟩
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have he : ¬2 ∣ p := fun h => (show ¬2 ∣ d by omega) (h.trans hpd)
    exact ⟨p,hp,by omega,hpd.trans hg⟩
  rintro ⟨p,hp,ho,hg⟩
  have := hp.two_le
  exact ⟨p,by omega,ho,hg⟩

theorem first_range {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hl : k < 15)
    (ho : hasOddFactor (n.gcd k)) (hm : ¬4 ∣ k/n.gcd k)
    (hf : n.totient ≤ 2*(2*n.gcd k).totient) : CanDissect n k := by
  let g := n.gcd k
  let q := n/g
  let m := k/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hx : n=q*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left n k)).symm
  have hy : k=g*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)).symm
  change hasOddFactor g at ho
  change ¬4 ∣ m at hm
  change n.totient ≤ 2*(2*g).totient at hf
  have hq : 0<q := Nat.pos_of_ne_zero fun e => by simp [e] at hx; omega
  have hpos : 0<m := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at hy; omega
  by_cases h : q ≤ 2
  · apply sides_divide_twice n k hn hk
    rw [hx,hy]
    rcases show q=1 ∨ q=2 by omega with e|e
    · rw [e,one_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [e,← mul_assoc]
    exact dvd_mul_right _ _
  by_cases h' : m ≤ 2
  · apply divides_twice_sides hn
    rw [hx,hy]
    rcases show m=1 ∨ m=2 by omega with e|e
    · exact ⟨2*q,by rw [e]; ring⟩
    exact ⟨q,by rw [e]; ring⟩
  have hg' : g=3 := by
    have hbound := Nat.mul_le_mul_left g (show 3 ≤ m by omega)
    have hfour : g ≠ 4 := ho.not_power 2
    obtain ⟨d,hd,_,hdg⟩ := ho
    have := Nat.le_of_dvd hg hdg
    omega
  rw [hg'] at hy
  have hm' : m=3 := by omega
  rw [hx,hg'] at hf
  have hc := (united_cases (by decide : 0<3) (by omega : 3≤q)).mp hf
  unfold casesFor at hc
  have hn' : n=12 := by rw [hx,hg']; omega
  have hk' : k=9 := by omega
  rw [hn',hk']
  exact Twelve.twelve_nine

theorem at_most_fourteen {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hl : k ≤ 14)
    (ho : ∃ p : ℕ, p.Prime ∧ p%2=1 ∧ p ∣ n.gcd k)
    (hm : ¬4 ∣ k/n.gcd k) (hf : n.totient ≤ 2*(2*n.gcd k).totient) :
    CanDissect n k :=
  first_range hn hk (by omega) (odd_prime.mpr ho) hm hf

#print axioms RegularDissection.Euler396.at_most_fourteen

end RegularDissection.Euler396
