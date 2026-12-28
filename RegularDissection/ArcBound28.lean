import RegularDissection.ArcScale28
import RegularDissection.SidesDivideTwice

namespace RegularDissection.Threshold

/-- The low branch needs no upper-range check. In both branches
indices already covered by N | 2K may be discarded. -/
def LowRange (M : ℕ) : Prop :=
  ∀ N K : ℕ, 3 ≤ N → 2 ≤ K → 3*Nat.gcd N K ≤ N →
    M ≤ Nat.gcd N K → K < 50*N → CanDissect N K

def HighRange : Prop :=
  ∀ N K : ℕ, 3*2^19 ≤ N → 50*N ≤ K → inRange N K → CanDissect N K

theorem reduced {N K : ℕ} (hN : 3 ≤ N) (ne : ¬N ∣ 2*K) :
    3*Nat.gcd N K ≤ N := by
  obtain ⟨r,hr⟩ := Nat.gcd_dvd_left N K
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_right N K
  have h : 3 ≤ r := by
    by_contra! a
    apply ne
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl|rfl|rfl
    · simp at hr
      omega
    · rw [hr,mul_one]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right N K) 2
    · refine ⟨k,?_⟩
      calc
        2*K = 2*(Nat.gcd N K*k) := congrArg (2*·) hk
        _ = (Nat.gcd N K*2)*k := by ring
        _ = N*k := congrArg (· * k) hr.symm
  exact (Nat.mul_le_mul_right _ h).trans (by rw [mul_comm r]; exact hr.ge)

theorem from_ranges {M N K : ℕ} (floor : 2^19 ≤ M)
    (lo : LowRange M) (hi : HighRange)
    (hN : 3 ≤ N) (hK : 2 ≤ K) (hg : M ≤ Nat.gcd N K) (cap : inRange N K) :
    CanDissect N K := by
  by_cases d : N ∣ 2*K
  · exact sides_divide_twice _ _ hN hK d
  have h := reduced hN d
  rcases lt_or_ge K (50*N) with small|large
  · exact lo _ _ hN hK h hg small
  · exact hi _ _ (by omega) large cap

theorem scale_ranges {M a k r : ℕ} (floor : 2^19 ≤ M)
    (lo : LowRange M) (hi : HighRange) (ha : M ≤ a)
    (early : ∀ n : ℕ, 0 < n → n < r → n ∣ 2*k)
    (fit : 15376*(halfOdd k-r)^2 ≤ r^5*a^3 ∨
      (2^28 ≤ r*a ∧ 3*k ≤ 6*r+r^3*a^2)) :
    Scale k a := by
  intro n t hN hK ht
  by_cases h : n < r
  · have pn : 0 < n := Nat.pos_of_ne_zero (by intro w; rw [w,zero_mul] at hN; omega)
    apply sides_divide_twice _ _ hN hK
    rw [← Nat.mul_assoc]
    obtain ⟨v,hv⟩ := early _ pn h
    exact ⟨v,by rw [hv]; ring⟩
  have hn := Nat.le_of_not_gt h
  have hg : t ≤ Nat.gcd (n*t) (k*t) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
      (Nat.dvd_gcd (dvd_mul_left _ _) (dvd_mul_left _ _))
  apply from_ranges floor lo hi hN hK ((ha.trans ht).trans hg)
  rcases fit with f|⟨h₀,f⟩
  · have e := small_scale hn ht f
    exact ⟨fun _ => e, fun _ => e.large⟩
  have v := h₀.trans (Nat.mul_le_mul hn ht)
  exact ⟨fun b => False.elim ((not_lt_of_ge v) b),fun _ => large_scale hn ht f⟩

theorem uniform_scale {M a k : ℕ} (floor : 2^19 ≤ M) (lo : LowRange M) (hi : HighRange)
    (ha : M ≤ a) (fit : 15376*(halfOdd k-3)^2 ≤ 243*a^3 ∨
      (89478486 ≤ a ∧ k ≤ 6+9*a^2)) : Scale k a := by
  refine scale_ranges (r:=3) floor lo hi ha ?_ ?_
  · intro n hn h
    rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
    · exact one_dvd _
    · exact dvd_mul_right _ _
  rcases fit with h|⟨p,q⟩
  · exact Or.inl h
  · right
    norm_num
    constructor <;> omega

end RegularDissection.Threshold
