import RegularDissection.QtrRGoals

noncomputable section
open scoped Classical
namespace RegularDissection.Quarter


def relaxed := ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → 2 ∣ n.gcd k →
  hasOddFactor (n.gcd k) → ¬4 ∣ k/n.gcd k →
  n.totient ≤ 4*(n.gcd k).totient → CanDissect n k

def twice := ∀ g q s : ℕ, 0<g → 2 ∣ g → hasOddFactor g →
  (q=3 ∨ q=5 ∧ ¬5 ∣ g) → 3≤s → s%2=1 → CanDissect (q*g) (g*(2*s))

theorem relaxed.weaken (h : relaxed) : even_common :=
  fun n k hn hk he ho hm hf => h n k hn hk he ho (by omega) hf

theorem relaxed.twice (h : relaxed) : twice := by
  intro g q s hg he ho hc hs hso
  have hq : 3 ≤ q := by omega
  have hn : 3 ≤ q*g := hq.trans (Nat.le_mul_of_pos_right _ hg)
  have hk : 2 ≤ g*(2*s) := (show 2≤2*s by omega).trans (Nat.le_mul_of_pos_left _ hg)
  let d := (q*g).gcd (g*(2*s))
  have h₁ : g ∣ d := Nat.dvd_gcd (dvd_mul_left _ _) (dvd_mul_right _ _)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  apply h _ _ hn hk (he.trans h₁) (ho.mul h₁)
  · change ¬4 ∣ g*(2*s)/d
    obtain ⟨b,hb⟩ := h₁
    have h₂ : 2*s=b*(g*(2*s)/d) := Nat.eq_of_mul_eq_mul_left hg
      (by rw [← mul_assoc g b,← hb,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)])
    intro h₃
    have ha : 4 ∣ 2*s := h₂.symm ▸ dvd_mul_of_dvd_right h₃ b
    omega
  have h₄ := Nat.le_of_dvd (Nat.totient_pos.mpr hd) (Nat.totient_dvd_of_dvd h₁)
  have h₅ : casesFor g q := by unfold casesFor;omega
  exact ((totient_cases hg he hq).mpr h₅).trans (Nat.mul_le_mul_left _ h₄)

theorem relax (h : even_common) (ht : twice) : relaxed := by
  intro n k hn hk he ho hm hf
  by_cases hu : (k/n.gcd k)%2=1
  · exact h _ _ hn hk he ho hu hf
  let g := n.gcd k
  let q := n/g
  let s := k/g/2
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hq : n=q*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left n k)).symm
  change ¬ 4 ∣ k/g at hm
  change ¬ (k/g)%2=1 at hu
  have hs : k/g=2*s := by unfold s;omega
  have hso : s%2=1 := by omega
  have hx : k=g*(2*s) := by rw [← hs];exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)).symm
  by_cases h₁ : s=1
  · apply divides_twice_sides hn
    rw [hq,hx,h₁]
    exact ⟨q,by ring⟩
  have h₂ : ¬2 ∣ q := by
    intro h'
    have hp : Nat.Coprime q (k/g) := Nat.coprime_div_gcd_div_gcd hg
    have := Nat.eq_one_of_dvd_coprimes hp h' (show 2 ∣ k/g by omega)
    omega
  by_cases h₃ : q=1
  · apply sides_divide_twice n k hn hk
    rw [hq,hx,h₃,one_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have h₀ : 0<q := Nat.pos_of_ne_zero fun e => by simp [e] at hq;omega
  have hne : q≠2 := fun e => h₂ (by rw [e])
  have hq' : 3 ≤ q := by omega
  have h₄ : casesFor g q := (totient_cases hg he hq').mp (by rwa [← hq])
  have hc : q=3 ∨ q=5 ∧ ¬5 ∣ g := by unfold casesFor at h₄; omega
  rw [hq,hx]
  exact ht _ _ _ hg he ho hc (by omega) hso

theorem strengthened : fourth ∧ relaxed ↔ figures ∧ twice := by
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨exact_cases.mp ⟨h₁,h₂.weaken⟩,h₂.twice⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨h₁.fourth,relax h₁.even h₂⟩

end RegularDissection.Quarter
