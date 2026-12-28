import Euler.Small

/-! The totient criterion in proofs/totient.md, including common factors that are
powers of two. The residual statements are propositions, not extra axioms. -/
namespace RegularDissection.Euler396
open Quarter

/-- The hypothesis in the public statement uses either an odd prime in the
common factor or an even reduced number of pieces. See also 'odd_prime'. -/
def criterion (n k : ℕ) : Prop :=
  let g := n.gcd k
  3 ≤ g ∧ n.totient ≤ 2 * (2*g).totient ∧ ¬ 4 ∣ k/g ∧
    (hasOddFactor g ∨ 2 ∣ k/g)

def full : Prop := ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → criterion n k → CanDissect n k

/-- Only the two reduced quotients 3 and 5 occur in the additional cases. -/
def powers (q : ℕ) : Prop := ∀ g m : ℕ, 4 ≤ g → (∃ r : ℕ, g = 2^r) →
  6 ≤ m → m % 4 = 2 → q.Coprime m → CanDissect (q*g) (m*g)

private theorem odd_dvd {g p : ℕ} (h : ¬ hasOddFactor g) (hp : 3 ≤ p) (ho : p%2=1) :
    ¬ p ∣ g := fun hd => h ⟨p,hp,ho,hd⟩

private theorem extra {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (h : criterion n k) (ho : ¬ hasOddFactor (n.gcd k)) :
    CanDissect n k ∨
    (4 ≤ n.gcd k ∧ (∃ r : ℕ, n.gcd k = 2^r) ∧
      6 ≤ k / n.gcd k ∧ k / n.gcd k % 4 = 2 ∧
      (n / n.gcd k = 3 ∨ n / n.gcd k = 5)) := by
  let g := n.gcd k
  let q := n/g
  let m := k/g
  have hx : n = q*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left n k)).symm
  have hy : k = m*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right n k)).symm
  change ¬ hasOddFactor g at ho
  obtain ⟨hg,hf,h₄,he⟩ := h
  change 3 ≤ g at hg
  change n.totient ≤ 2*(2*g).totient at hf
  change ¬ 4 ∣ m at h₄
  have hm : 2 ∣ m := he.resolve_left ho
  have mp : 0 < m := Nat.pos_of_ne_zero fun e => by rw [e,zero_mul] at hy; omega
  have qp : 0 < q := Nat.pos_of_ne_zero fun e => by rw [e,zero_mul] at hx; omega
  have even : 2 ∣ g := by
    by_contra hn'
    exact ho ⟨g,hg,by omega,dvd_refl g⟩
  have hp : 0 < g := by omega
  have cop : Nat.Coprime q m := Nat.coprime_div_gcd_div_gcd hp
  have hodd : ¬ 2 ∣ q := fun hq => by
    have htwo := Nat.dvd_gcd hq hm
    rw [cop.gcd_eq_one] at htwo
    omega
  by_cases sm : m ≤ 2
  · left
    apply divides_twice_sides hn
    rw [hx,hy,show m=2 by omega]
    exact ⟨q,by ring⟩
  by_cases sq : q ≤ 2
  · left
    apply sides_divide_twice _ _ hn hk
    rw [hx,hy,show q=1 by omega]
    exact ⟨2*m,by ring⟩
  have pow : ∃ r : ℕ, g = 2^r := by
    by_contra h'
    exact ho ((odd_factor_iff hp).mpr fun i hi => h' ⟨i,hi⟩)
  rw [hx] at hf
  have hc := (united_cases hp (by omega : 3 ≤ q)).mp hf
  unfold casesFor at hc
  right
  change 4 ≤ g ∧ _ ∧ 6 ≤ m ∧ m%4 = 2 ∧ (q=3 ∨ q=5)
  exact ⟨by omega,pow,by omega,by omega,by omega⟩

theorem full.united (h : full) : Quarter.united := by
  intro n k hn hk ho hm hf
  have hg := Nat.gcd_pos_of_pos_left k (show 0<n by omega)
  apply h n k hn hk
  refine ⟨?_,hf,hm,Or.inl ho⟩
  obtain ⟨d,hd,_,hdg⟩ := ho
  exact hd.trans (Nat.le_of_dvd hg hdg)

theorem full.powers (h : full) {q : ℕ} (hq : q=3 ∨ q=5) : Euler396.powers q := by
  rintro g m hg ⟨r,hr⟩ hm hd hc
  have hp : 0 < g := by omega
  have ho : ¬ hasOddFactor g := fun ho => ho.not_power r hr
  have he : 2 ∣ g := by
    by_contra h₂
    exact ho ⟨g,by omega,by omega,dvd_refl g⟩
  have h₅ : ¬ 5 ∣ g := odd_dvd ho (by decide) (by decide)
  have hf := (united_cases hp (by omega : 3 ≤ q)).mpr
    (Or.inl (show casesFor g q by unfold casesFor; omega))
  apply h _ _ ((show 3 ≤ q by omega).trans (Nat.le_mul_of_pos_right q hp))
    ((show 2 ≤ m by omega).trans (Nat.le_mul_of_pos_right m hp))
  unfold criterion
  dsimp only
  rw [Nat.gcd_mul_right, hc.gcd_eq_one, one_mul, Nat.mul_div_cancel _ hp]
  exact ⟨by omega,hf,by omega,Or.inr (by omega)⟩

theorem full_iff : full ↔ united ∧ powers 3 ∧ powers 5 := by
  refine ⟨fun h => ⟨h.united,h.powers (Or.inl rfl),h.powers (Or.inr rfl)⟩,?_⟩
  rintro ⟨u,h₃,h₅⟩ n k hn hk h
  by_cases ho : hasOddFactor (n.gcd k)
  · exact u _ _ hn hk ho h.2.2.1 h.2.1
  rcases extra hn hk h ho with h'|⟨hg,hp,hm,hd,hq⟩
  · exact h'
  have hc : Nat.Coprime (n/n.gcd k) (k/n.gcd k) :=
    Nat.coprime_div_gcd_div_gcd (by omega)
  have hr : powers (n/n.gcd k) := by rcases hq with e|e <;> rw [e] <;> assumption
  simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left n k),
    Nat.div_mul_cancel (Nat.gcd_dvd_right n k)] using hr _ _ hg hp hm hd hc

/-- The family in proofs/six-bars.md. -/
def sixBars : Prop := ∀ t m : ℕ, 0 < t → 0 < m → ¬ 3 ∣ t →
  CanDissect (6*t) (2*m*t)

theorem sixBars.three (h : sixBars) : powers 3 := by
  rintro g m hg ⟨r,hr⟩ hm _ _
  have ho : ¬ hasOddFactor g := fun ho => ho.not_power r hr
  have he : 2 ∣ g := by
    by_contra h₂
    exact ho ⟨g,by omega,by omega,dvd_refl g⟩
  have h₃ : ¬ 3 ∣ g := odd_dvd ho (by decide) (by decide)
  obtain ⟨t,ht⟩ := he
  have ht' : ¬ 3 ∣ t := fun hd => h₃ (ht.symm ▸ dvd_mul_of_dvd_right hd 2)
  rw [ht,show 3*(2*t)=6*t by ring,show m*(2*t)=2*m*t by ring]
  exact h t m (by omega) (by omega) ht'

/-- Once the six-sided multiple family is available, the old criterion
needs only the power-of-two branch with reduced side count five. -/
theorem with_six (h : sixBars) : full ↔ united ∧ powers 5 := by
  rw [full_iff]
  exact ⟨fun x => ⟨x.1,x.2.2⟩,fun x => ⟨x.1,h.three,x.2⟩⟩

/-- Any proof of the old criterion for fewer than 24 pieces transfers
unchanged to the full criterion. -/
theorem below_twenty_four {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hl : k < 24)
    (h : criterion n k)
    (old : hasOddFactor (n.gcd k) → CanDissect n k) : CanDissect n k := by
  by_cases ho : hasOddFactor (n.gcd k)
  · exact old ho
  rcases extra hn hk h ho with e|⟨hg,_,hm,_⟩
  · exact e
  have := Nat.mul_le_mul hm hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_right n k)] at this
  omega

theorem small {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hl : k ≤ 14)
    (h : criterion n k) : CanDissect n k :=
  below_twenty_four hn hk (by omega) h fun ho =>
    first_range hn hk (by omega) ho h.2.2.1 h.2.1

#print axioms full_iff
#print axioms with_six
#print axioms small

end RegularDissection.Euler396
