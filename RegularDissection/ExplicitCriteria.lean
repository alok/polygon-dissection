import RegularDissection.CurrentScale28

/-! Reductions for the explicit bounds in proofs/explicit.md, Theorem 2.
Only the two hypotheses in that article's geometric argument are used to
eliminate the large multipliers. The five smaller ones must still be proved. -/
namespace RegularDissection.Threshold

/-- The linear estimate, with the two improved constants already included. -/
def linearBound (k : ℕ) :=
  if k = 3 ∨ k = 6 then 11000 else 7000 * (halfOdd k - 1)

/-- Removing a common factor cannot increase the required lower bound.
Here both parameters are positive and the divisor is at least three. -/
theorem linearBound_dvd {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k) (h : m ∣ k) :
    linearBound m ≤ linearBound k := by
  by_cases h₁ : k = m
  · rw [h₁]
  obtain ⟨a,rfl⟩ := h
  have ha : 2 ≤ a := by
    by_contra! small
    rcases (show a=0 ∨ a=1 by omega) with e|e <;> simp [e] at hk h₁
  have h₂ := Nat.mul_le_mul_left m ha
  have h₃ := half_lower (K:=m*a)
  have h₄ : halfOdd m ≤ m := Nat.div_le_self _ _
  unfold linearBound
  split_ifs <;> omega

/-- The exact part of the linear estimate still needed beyond the two
geometric hypotheses of the square-root estimate. The base n is unbounded. -/
def smallMultipliers : Prop :=
  ∀ n k t : ℕ, 3 ≤ n → n.Coprime k →
    (k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 8 ∨ k = 10) →
    linearBound k ≤ t → t < 32768 → CanDissect (n*t) (k*t)

private theorem in_short_list {k : ℕ} (hk : 3 ≤ k) (h₄ : k ≠ 4)
    (hj : halfOdd k < 6) : k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 8 ∨ k = 10 := by
  have h := half_lower (K:=k)
  have h₇ : halfOdd 7 = 7 := by decide
  have h₉ : halfOdd 9 = 9 := by decide
  have a : k ≠ 7 := by intro e; rw [e,h₇] at hj; omega
  have b : k ≠ 9 := by intro e; rw [e,h₉] at hj; omega
  omega

private theorem reduced_linear (lo : lowerBand 32768) (hi : upperBand 98304 32)
    (hs : smallMultipliers) {n k t : ℕ} (hN : 3 ≤ n*t) (hK : 2 ≤ k*t)
    (cop : n.Coprime k) (ht : linearBound k ≤ t) : CanDissect (n*t) (k*t) := by
  by_cases hn : n ≤ 2
  · have hp : n ≠ 0 := by intro a; rw [a,zero_mul] at hN; omega
    apply sides_divide_twice _ _ hN hK
    rw [← mul_assoc]
    apply Nat.mul_dvd_mul_right
    rcases (show n=1 ∨ n=2 by omega) with e|e
    · rw [e]
      exact one_dvd _
    · rw [e]
      exact dvd_mul_right _ _
  by_cases hd : k ∣ 4
  · exact divides_four_sides _ _ hN hK (lift hd)
  have hk : 3 ≤ k := by
    by_contra! h
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with e|e|e
    · rw [e,zero_mul] at hK; omega
    · exact hd (e.symm ▸ one_dvd 4)
    · exact hd (e.symm ▸ (by decide : 2 ∣ 4))
  have hj := half_lower (K:=k)
  by_cases h : halfOdd k < 6
  · by_cases hsmall : t < 32768
    · exact hs n k t (by omega) cop (in_short_list hk (by rintro rfl; exact hd dvd_rfl) h) ht hsmall
    exact uniform905 lo hi (by omega) n t hN hK (by omega)
  have b : halfOdd k ≤ k := Nat.div_le_self _ _
  have e : k ≠ 6 := by intro e; rw [e] at h; exact h (by decide)
  have a : k ≠ 3 := by omega
  rw [linearBound,ite_eq_right (not_or.mpr ⟨a,e⟩)] at ht
  have ht' : 32768 ≤ t := by omega
  have ht₂ : t ≤ t^2 := by nlinarith
  exact all_scales (a:=t) lo hi ht' (by omega) (by omega) n t hN hK le_rfl

theorem linear_iff (lo : lowerBand 32768) (hi : upperBand 98304 32) :
    (∀ k : ℕ, 3 ≤ k → Scale k (linearBound k)) ↔ smallMultipliers := by
  constructor
  · intro h n k t hn _ hk ht _
    have hp : 0 < t := by
      rcases hk with rfl|rfl|rfl|rfl|rfl <;>
        exact lt_of_lt_of_le (by decide) ht
    exact h k (by omega) n t (hn.trans (Nat.le_mul_of_pos_right _ hp))
      ((show 2 ≤ k by omega).trans (Nat.le_mul_of_pos_right _ hp)) ht
  intro h k hk n t hN hK ht
  let d := Nat.gcd n k
  have hp : 0 < d := Nat.gcd_pos_of_pos_right n (by omega)
  have h₁ : n/d*(d*t) = n*t := by rw [← mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left n k)]
  have h₂ : k/d*(d*t) = k*t := by rw [← mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_right n k)]
  rw [← h₁,← h₂]
  have hn' : 3 ≤ n/d*(d*t) := h₁.symm ▸ hN
  have hk' : 2 ≤ k/d*(d*t) := h₂.symm ▸ hK
  by_cases hm : 3 ≤ k/d
  · have hdiv : k/d ∣ k := ⟨d,(Nat.div_mul_cancel (Nat.gcd_dvd_right n k)).symm⟩
    exact reduced_linear lo hi h hn' hk' (Nat.coprime_div_gcd_div_gcd hp)
      ((linearBound_dvd hm hk hdiv).trans (ht.trans (Nat.le_mul_of_pos_left _ hp)))
  have hp' : 0 < k/d := Nat.pos_of_ne_zero fun e => by rw [e,zero_mul] at hk'; omega
  exact divides_four_sides _ _ hn' hk' (lift (by
    rcases (show k/d=1 ∨ k/d=2 by omega) with e|e <;> rw [e] <;> decide))

/-- Both estimates apply to the same least positive threshold. -/
theorem sharp_bounds {k : ℕ} (hk : 3 ≤ k) (lo : lowerBand 32768)
    (hi : upperBand 98304 32) (hs : smallMultipliers) :
    ∃ a : ℕ, Sharp k a ∧
      a ≤ min (linearBound k) (max 32768 ⌈Real.sqrt ((↑(32*(k-6):ℕ):ℝ) / 27)⌉₊) ∧
      (k ≤ 905969670 → a ≤ 32768) := by
  obtain ⟨a,ha,hr⟩ := sharp32 k lo hi
  have h : Scale k (linearBound k) := (linear_iff lo hi).mpr hs k hk
  have hp : 0 < linearBound k := by
    have b := half_lower (K:=k)
    unfold linearBound
    split <;> omega
  exact ⟨a,ha,le_min (ha.2.2 _ hp h) hr,fun hm =>
    ha.2.2 _ (by decide) (uniform905 lo hi hm)⟩

/-- For the two odd families of proofs/five-ten.md an upper bound at
multiplier three leaves only the smaller common factors to check. -/
theorem odd_three_iff {b : ℕ} (hb : Scale 3 b) :
    (∀ a : ℕ, 3 ≤ a → Odd a → CanDissect (5*a) (3*a) ∧ CanDissect (10*a) (3*a)) ↔
    (∀ a : ℕ, 3 ≤ a → Odd a → a < b →
      CanDissect (5*a) (3*a) ∧ CanDissect (10*a) (3*a)) := by
  refine ⟨fun h a ha ho _ => h a ha ho,?_⟩
  intro h a ha ho
  rcases lt_or_ge a b with hlt|hge
  · exact h a ha ho hlt
  exact ⟨hb 5 a (by omega) (by omega) hge,hb 10 a (by omega) (by omega) hge⟩

/-- The first two theorems in proofs/explicit.md as a single condition
on the actual side and piece counts. -/
def explicitRange : Prop :=
  ∀ N K : ℕ, 3 ≤ N → 2 ≤ K →
    (min 32768 (linearBound (K / N.gcd K)) ≤ N.gcd K ∨
      98304 ≤ N ∧ 11*N ≤ halfOdd K) →
    (32*(K-2*N) ≤ N^3 ∨ 2^28 ≤ N ∧ 3*(K-2*N) ≤ N^3) → CanDissect N K

private theorem small_ratio_cap {N K : ℕ} (hn : 32 ≤ N) (hk : K ≤ 22*N) :
    32*(K-2*N) ≤ N^3 := by
  have hp := Nat.mul_le_mul_right N (Nat.mul_le_mul hn hn)
  rw [show N^3 = N*N*N by ring]
  omega

theorem explicit_iff :
    explicitRange ↔ lowerBand 32768 ∧ upperBand 98304 32 ∧
      upperBand (2^28) 3 ∧ smallMultipliers := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro N K hn hk r g j
      have := half_lower (K:=K)
      exact h N K hn hk (Or.inl ((min_le_left _ _).trans g))
        (Or.inl (small_ratio_cap (by omega) (by omega)))
    · intro N K b hn hk j _ c
      exact h N K hn hk (Or.inr ⟨b,j⟩) (Or.inl c)
    · intro N K b hn hk j _ c
      exact h N K hn hk (Or.inr ⟨by omega,j⟩) (Or.inr ⟨b,c⟩)
    intro n k t hn cop hk ht _
    have lo : 32 ≤ t := by
      rcases hk with rfl|rfl|rfl|rfl|rfl <;> exact le_trans (by decide) ht
    have a : t ≤ n*t := Nat.le_mul_of_pos_left _ (by omega)
    have b : t ≤ k*t := Nat.le_mul_of_pos_left _ (by omega)
    apply h _ _ (by omega) (by omega)
    · rw [Nat.gcd_mul_right,cop.gcd_eq_one,one_mul,Nat.mul_div_cancel _ (by omega : 0<t)]
      exact Or.inl ((min_le_right _ _).trans ht)
    apply Or.inl
    apply small_ratio_cap (by omega)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  rintro ⟨lo,hi,far,hs⟩ N K hn hk test cap
  by_cases d : N ∣ 2*K
  · exact sides_divide_twice _ _ hn hk d
  have red := reduced hn d
  rcases test with g|j
  · by_cases hg : 32768 ≤ N.gcd K
    · rcases lt_or_ge (halfOdd K) (11*N) with l|u
      · exact lo _ _ hn hk red hg l
      rcases cap with c|⟨b,c⟩
      · exact hi _ _ (by omega) hn hk u red c
      exact far _ _ b hn hk u red c
    have small : linearBound (K/N.gcd K) ≤ N.gcd K :=
      (min_le_iff.mp g).resolve_left hg
    have h₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left N K)
    have h₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right N K)
    have hN : 3 ≤ N/N.gcd K*N.gcd K := by rwa [h₁]
    have hK : 2 ≤ K/N.gcd K*N.gcd K := by rwa [h₂]
    simpa only [h₁,h₂] using reduced_linear lo hi hs hN hK
      (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))) small
  rcases cap with c|⟨b,c⟩
  · exact hi _ _ j.1 hn hk j.2 red c
  exact far _ _ b hn hk j.2 red c

/-- The lower endpoint in proofs/explicit.md, Theorem 4. -/
def divisorStart (N K : ℕ) : Prop :=
  4500000 ≤ N ∧ ∃ d : ℕ, d ∣ N ∧
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ d ∧ q ∣ d) ∧
    ((1500000 ≤ d ∧ 2*d ≤ K) ∨ (1000000 ≤ d ∧ 25*d ≤ K))

/-- The two remaining interval statements in the same article. -/
def intervals : Prop :=
  (∀ N K : ℕ, 2^30 ≤ N → N + 32768 ≤ K → K ≤ 2*N + N^3/3 → CanDissect N K) ∧
  (∀ N K : ℕ, divisorStart N K → K ≤ N^2 → CanDissect N K)

/-- Both cubic and quadratic upper endpoints disappear in the remaining
geometric problem. All counts left here are below 22N, and odd counts
are below 11N. -/
theorem intervals_iff (h : explicitRange) :
    intervals ↔ ∀ N K : ℕ, (2^30 ≤ N ∧ N+32768 ≤ K ∨ divisorStart N K) →
      halfOdd K < 11*N → N.gcd K < min 32768 (linearBound (K/N.gcd K)) →
      ¬ N ∣ 2*K → ¬ K ∣ 4*N → CanDissect N K := by
  constructor
  · rintro ⟨h₁,h₂⟩ N K start short _ _ _
    have := half_lower (K:=K)
    rcases start with ⟨b,k⟩|h'
    · have cap := small_ratio_cap (N:=N) (K:=K) (by omega) (by omega)
      exact h₁ N K b k (by omega)
    have b := h'.1
    have sq := Nat.mul_le_mul_right N (by omega : 22 ≤ N)
    rw [← pow_two] at sq
    exact h₂ N K h' (by omega)
  intro rest
  have both (N K : ℕ) (n : 98304 ≤ N) (k : 2 ≤ K)
      (start : 2^30 ≤ N ∧ N+32768 ≤ K ∨ divisorStart N K)
      (cap : 32*(K-2*N) ≤ N^3 ∨ 2^28 ≤ N ∧ 3*(K-2*N) ≤ N^3) : CanDissect N K := by
    by_cases d : N ∣ 2*K
    · exact sides_divide_twice _ _ (by omega) k d
    by_cases f : K ∣ 4*N
    · exact divides_four_sides _ _ (by omega) k f
    rcases lt_or_ge (halfOdd K) (11*N) with small|big
    · rcases lt_or_ge (N.gcd K) (min 32768 (linearBound (K/N.gcd K))) with short|large
      · exact rest N K start small short d f
      exact h N K (by omega) k (Or.inl large) cap
    exact h N K (by omega) k (Or.inr ⟨n,big⟩) cap
  constructor
  · intro N K b k cap
    exact both N K (by omega) (by omega) (Or.inl ⟨b,k⟩) (Or.inr ⟨by omega,by omega⟩)
  intro N K start cap
  have b := start.1
  have hk : 2 ≤ K := by
    obtain ⟨_,d,_,_,hd⟩ := start
    omega
  apply both N K (by omega) hk (Or.inr start)
  have c := Nat.mul_le_mul_left (N^2) (by omega : 32 ≤ N)
  rw [show N^2*N = N^3 by ring] at c
  exact Or.inl (by omega)

#print axioms linear_iff
#print axioms sharp_bounds
#print axioms odd_three_iff
#print axioms explicit_iff
#print axioms intervals_iff
end RegularDissection.Threshold
