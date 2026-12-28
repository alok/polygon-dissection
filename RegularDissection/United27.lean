import RegularDissection.QtrRTwice

/- The geometric equivalence for (396) uses the earlier four rows. -/
noncomputable section
open scoped Classical
namespace RegularDissection.Quarter

def united := ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → hasOddFactor (n.gcd k) →
  ¬4 ∣ k/n.gcd k → n.totient ≤ 2*(2*n.gcd k).totient → CanDissect n k

/-- Added rows only. No coprimality assumption on the number of copies. -/
def oddRows := ∀ g q m : ℕ, 0<g → hasOddFactor g → ¬2 ∣ g → ¬3 ∣ g →
  (q=3 ∨ q=6 ∧ m%2=1) → 3 ≤ m → ¬4 ∣ m → CanDissect (q*g) (g*m)

theorem double_le (n : ℕ) : (2*n).totient ≤ 2*n.totient := by
  by_cases h : 2 ∣ n
  · exact (Nat.totient_mul_of_dvd h).le
  rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h]
  omega

/-- Double both arguments once, then use the same four-denominator bound
for all g. Only the numerator factors 3 and 5 require a second look. -/
theorem united_cases {g q : ℕ} (hg : 0<g) (hq : 3≤q) :
    (q*g).totient ≤ 2*(2*g).totient ↔
      casesFor g q ∨ (q=3 ∨ q=6) ∧ ¬3 ∣ g := by
  by_cases he : 2 ∣ g
  · rw [Nat.totient_mul_of_dvd he,← mul_assoc,show (2:ℕ)*2=4 by decide,totient_cases hg he hq]
    unfold casesFor
    omega
  have h₂ : (2*g).totient=g.totient := by
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two he]
    simp
  have hp := Nat.totient_pos.mpr hg
  constructor
  · intro h
    have hd : (q*(2*g)).totient ≤ 4*(2*g).totient := by
      rw [show q*(2*g)=2*(q*g) by ring]
      exact (double_le _).trans (by omega)
    have hc := Progressions.Skew.at_most_four (dvd_mul_right 2 g)
      (show 0<2*g by omega) (show 0<q by omega) hd
    rcases hc with hq'|⟨rfl,h₅⟩|⟨rfl,h₆⟩
    · rcases show q=3 ∨ q=4 by omega with rfl|rfl
      · refine Or.inr ⟨Or.inl rfl,fun h₃ => ?_⟩
        rw [Nat.totient_mul_of_dvd h₃] at h
        omega
      exact Or.inl (Or.inl rfl)
    · have hh : ¬5 ∣ g := fun hh => h₅ (dvd_mul_of_dvd_right hh 2)
      rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) hh] at h
      omega
    exact Or.inr ⟨Or.inr rfl,fun h₃ => h₆ (dvd_mul_of_dvd_right h₃ 2)⟩
  rintro (h|⟨rfl|rfl,h₃⟩)
  · unfold casesFor at h
    obtain rfl := h.resolve_right (fun hh => he hh.1)
    rw [show 4*g=2*(2*g) by ring,Nat.totient_mul_of_dvd (dvd_mul_right 2 g)]
  · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three h₃,h₂]
  have h₆ : ¬3 ∣ 2*g := by omega
  rw [show 6*g=3*(2*g) by ring,Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three h₆]

theorem united.scaled (h : united) {n k t : ℕ} (hn : 3≤n) (hk : 2≤k)
    (ho : hasOddFactor t) (hd : t ∣ n) (hd' : t ∣ k)
    (hm : ¬4 ∣ k/t) (hf : n.totient ≤ 2*(2*t).totient) : CanDissect n k := by
  have hg := Nat.gcd_pos_of_pos_left k (show 0<n by omega)
  have ht : 0<t := Nat.pos_of_ne_zero fun e => by simp [e] at hd;omega
  have hx := Nat.dvd_gcd hd hd'
  apply h n k hn hk (ho.mul hx)
  · obtain ⟨b,hb⟩ := hx
    have hw : k/t=b*(k/n.gcd k) := Nat.eq_of_mul_eq_mul_left ht
      (by rw [Nat.mul_div_cancel' hd',← mul_assoc,← hb,Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)])
    rw [hw] at hm
    exact fun e => hm (dvd_mul_of_dvd_right e b)
  exact hf.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
    (Nat.totient_dvd_of_dvd (Nat.mul_dvd_mul_left 2 hx))))

theorem united.relaxed (h : united) : relaxed := by
  intro n k hn hk he ho hm hf
  apply h n k hn hk ho hm
  rw [Nat.totient_mul_of_dvd he]
  omega

theorem united.fourth (h : united) : fourth := by
  intro n k hn hk hd ho
  by_cases he : n ∣ 2*k
  · exact sides_divide_twice n k hn hk he
  obtain ⟨h₁,h₂⟩ := four_denom (by omega) hd he
  have hg := Nat.gcd_pos_of_pos_left k (show 0<n by omega)
  have hho : hasOddFactor (n.gcd k) := by
    apply (odd_factor_iff hg).mpr
    intro t ht
    exact ho (2+t) (by rw [pow_add,← ht];exact h₁)
  apply h n k hn hk hho (by omega)
  calc
    n.totient = (4*n.gcd k).totient := congrArg Nat.totient h₁
    _ ≤ _ := (united_cases hg (by decide : 3≤4)).mpr (Or.inl (Or.inl rfl))

theorem united.oddRows (h : united) : oddRows := by
  intro g q m hg ho _ h₃ hq hm h₄
  have hq' : 3 ≤ q := by omega
  have hn := hq'.trans (Nat.le_mul_of_pos_right q hg)
  have hk := (show 2≤m by omega).trans (Nat.le_mul_of_pos_left m hg)
  exact h.scaled hn hk ho (dvd_mul_left g q) (dvd_mul_right g m)
    (by rwa [Nat.mul_div_cancel_left _ hg])
    ((united_cases hg hq').mpr (Or.inr ⟨by omega,h₃⟩))

theorem united_iff : united ↔ (fourth ∧ relaxed) ∧ oddRows := by
  refine ⟨fun h => ⟨⟨h.fourth,h.relaxed⟩,h.oddRows⟩,?_⟩
  rintro ⟨⟨h₄,he⟩,hr⟩ n k hn hk ho hm hf
  let g := n.gcd k
  let q := n/g
  let m := k/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hx : n=q*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left n k)).symm
  have hy : k=g*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)).symm
  change hasOddFactor g at ho
  change ¬4 ∣ m at hm
  change n.totient ≤ 2*(2*g).totient at hf
  by_cases h₂ : 2 ∣ g
  · rw [Nat.totient_mul_of_dvd h₂] at hf
    exact he n k hn hk h₂ ho hm (by change n.totient ≤ 4*g.totient;omega)
  have hq : 0<q := Nat.pos_of_ne_zero fun e => by simp [e] at hx;omega
  by_cases hu : q≤2
  · apply sides_divide_twice n k hn hk
    rw [hx,hy]
    rcases show q=1 ∨ q=2 by omega with e|e
    · rw [e,one_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [e,←mul_assoc]
    exact dvd_mul_right _ _
  rw [hx] at hf
  rcases (united_cases hg (by omega : 3≤q)).mp hf with hc|⟨hc,h₃⟩
  · unfold casesFor at hc
    have hh : n=4*g := by rw [hx,hc.resolve_right (fun hh => h₂ hh.1)]
    apply h₄ n k hn hk
    · rw [hh,hy,←mul_assoc]
      exact dvd_mul_right _ _
    exact (ho.mul (Nat.gcd_dvd_left _ _)).not_power
  by_cases hs : 3≤m
  · have hq' : q=3 ∨ q=6 ∧ m%2=1 := by
      rcases hc with hj|hj
      · exact Or.inl hj
      have hcop : Nat.Coprime q m := Nat.coprime_div_gcd_div_gcd hg
      have hne : ¬2 ∣ m := fun h => by
        have := Nat.eq_one_of_dvd_coprimes hcop (show 2 ∣ q by omega) h
        omega
      exact Or.inr ⟨hj,by omega⟩
    rw [hx,hy]
    exact hr g q m hg ho h₂ h₃ hq' hs hm
  have hm' : 0<m := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at hy;omega
  apply divides_twice_sides hn
  rw [hx,hy]
  rcases show m=1 ∨ m=2 by omega with h'|h'
  · exact ⟨2*q,by rw [h'];ring⟩
  exact ⟨q,by rw [h'];ring⟩

theorem united_geometric : united ↔ (figures ∧ twice) ∧ oddRows :=
  united_iff.trans (and_congr strengthened Iff.rfl)

end RegularDissection.Quarter
