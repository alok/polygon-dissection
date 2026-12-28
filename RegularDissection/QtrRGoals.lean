import RegularDissection.QtrRRatios

noncomputable section
open scoped Classical
namespace RegularDissection.Quarter


def fourth := ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → n ∣ 4*k →
  (∀ t : ℕ, n ≠ 2^t) → CanDissect n k

def even_common := ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → 2 ∣ n.gcd k →
  hasOddFactor (n.gcd k) → (k/n.gcd k)%2=1 →
  n.totient ≤ 4*(n.gcd k).totient → CanDissect n k

/-- Only these geometric instances are needed. All common factors may
be used, the parameters q and m need not be reduced. -/
def figures := ∀ g q m : ℕ, 0<g → hasOddFactor g → casesFor g q →
  3 ≤ m → m%2=1 → CanDissect (q*g) (g*m)

theorem figures.specialize (h : figures) {n k g q m : ℕ} (hn : 3 ≤ n)
    (hk : 2 ≤ k) (hn' : n=q*g) (hk' : k=g*m)
    (ho : hasOddFactor g) (hm : m%2=1) (hc : 3 ≤ q → casesFor g q) :
    CanDissect n k := by
  have hg : 0<g := Nat.pos_of_ne_zero fun e => by simp [e] at hn';omega
  by_cases h₁ : m=1
  · apply divides_sides hn
    rw [hk',h₁,mul_one,hn']
    exact dvd_mul_left _ _
  by_cases hq : 3 ≤ q
  · rw [hn',hk']
    exact h g q m hg ho (hc hq) (by omega) hm
  apply sides_divide_twice n k hn hk
  have h₀ : 0<q := Nat.pos_of_ne_zero fun e => by simp [e] at hn';omega
  rw [hn',hk']
  rcases show q=1 ∨ q=2 by omega with h₂|h₂
  · rw [h₂,one_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [h₂,← mul_assoc]
  exact dvd_mul_right _ _

theorem figures.fourth (h : figures) : fourth := by
  intro n k hn hk hd ho
  by_cases he : n ∣ 2*k
  · exact sides_divide_twice n k hn hk he
  obtain ⟨h₁,h₂⟩ := four_denom (by omega) hd he
  have h₃ : hasOddFactor (n.gcd k) := by
    apply (odd_factor_iff (Nat.gcd_pos_of_pos_left k (by omega))).mpr
    intro t ht
    apply ho (2+t)
    rw [pow_add,← ht]
    exact h₁
  exact h.specialize hn hk h₁ (Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)).symm
    h₃ h₂ (fun _ => Or.inl rfl)

theorem figures.even (h : figures) : even_common := by
  intro n k hn hk he ho hm hf
  have hg := Nat.gcd_pos_of_pos_left k (show 0<n by omega)
  have h₁ := (Nat.div_mul_cancel (Nat.gcd_dvd_left n k)).symm
  apply h.specialize hn hk h₁ (Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)).symm ho hm
  intro hq
  apply (totient_cases hg he hq).mp
  rwa [← h₁]

theorem exact_cases : fourth ∧ even_common ↔ figures := by
  refine ⟨?_,fun h => ⟨h.fourth,h.even⟩⟩
  rintro ⟨hf,he⟩ g q m hg ho hc hm hmo
  have hq : 3 ≤ q := by unfold casesFor at hc;omega
  have hn : 3 ≤ q*g := hq.trans (Nat.le_mul_of_pos_right _ hg)
  have hk : 2 ≤ g*m := (show 2≤m by omega).trans (Nat.le_mul_of_pos_left _ hg)
  by_cases h₄ : q=4
  · subst q
    apply hf _ _ hn hk
    · rw [← mul_assoc];exact dvd_mul_right _ _
    exact (ho.mul (dvd_mul_left _ _)).not_power
  have hd := (hc.resolve_left h₄).1
  obtain ⟨h₁,h₂,h₃,h₅⟩ := through_gcd hd ho (dvd_mul_left g q) (m:=m) rfl
    hmo (by omega) ((totient_cases hg hd hq).mpr hc)
  exact he _ _ hn hk h₁ h₂ h₃ h₅

end RegularDissection.Quarter
