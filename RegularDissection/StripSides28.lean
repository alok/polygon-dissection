import RegularDissection.StripAverage28

open Finset
open scoped Classical
namespace RegularDissection.Frame

variable {ι : Type*} [Fintype ι]

noncomputable def clipped28 (R v : ℝ) := max (-R) (min v R)
noncomputable def turn28 (v r c : ℝ) : ℝ :=
  if v+r<c then 1 else if c<v-r then -1 else 0
noncomputable def exception28 (v r c : ℝ) : ℝ := if |c-v| ≤ r then 1 else 0
noncomputable def base28 (R v r c : ℝ) : ℝ :=
  if c<v-r then clipped28 R v else -R
noncomputable def height28 (R v r c : ℝ) : ℝ :=
  R + clipped28 R v * turn28 v r c + R * exception28 v r c

theorem antipodes28 {R v r c : ℝ} (hr : 0 ≤ R) (ha : 0 ≤ r) :
    clipped28 R v * turn28 v r c + clipped28 R v * turn28 v r (-c) ≤ 0 := by
  rw [← mul_add]
  rcases le_total 0 v with h|h
  · apply mul_nonpos_of_nonneg_of_nonpos
    · exact le_max_of_le_right (le_min h hr)
    · unfold turn28
      split_ifs <;> linarith
  · apply mul_nonpos_of_nonpos_of_nonneg
    · exact max_le (neg_nonpos.mpr hr) ((min_le_left ..).trans h)
    · unfold turn28
      split_ifs <;> linarith

theorem cut28 {R v r c : ℝ} (hr : 0 ≤ R) (ha : 0 ≤ r) :
    0 ≤ height28 R v r c ∧ ∀ y : ℝ, -R ≤ y → y ≤ R →
      (v+r<c → y≤v) → (c<v-r → v≤y) →
      base28 R v r c ≤ y ∧ y ≤ base28 R v r c + height28 R v r c := by
  have lo : -R ≤ clipped28 R v := le_max_left ..
  have hi : clipped28 R v ≤ R := max_le (by linarith) (min_le_right ..)
  unfold height28 base28 turn28 exception28
  by_cases h : v+r<c
  · have h' : ¬c<v-r := by linarith
    have e : ¬|c-v|≤r := by rw [abs_le]; intro hh; linarith [hh.2]
    simp only [ite_eq_left h, ite_eq_right h', ite_eq_right e]
    refine ⟨by linarith, fun y a b l _ => ⟨a, ?_⟩⟩
    have : y ≤ clipped28 R v := le_max_of_le_right (le_min (l h) b)
    linarith
  by_cases h' : c<v-r
  · have e : ¬|c-v|≤r := by rw [abs_le]; intro hh; linarith [hh.1]
    simp only [ite_eq_right h, ite_eq_left h', ite_eq_right e]
    exact ⟨by linarith, fun y a b _ u =>
      ⟨max_le a ((min_le_left ..).trans (u h')), by linarith⟩⟩
  have e : |c-v|≤r := by rw [abs_le]; constructor <;> linarith
  simp only [ite_eq_right h, ite_eq_right h', ite_eq_left e]
  exact ⟨by linarith, fun y a b _ _ => ⟨a, by linarith⟩⟩

/-- Strict span, closed endpoints. Covers both one endpoint and a complete step. -/
theorem exceptions28 (c : ι → ℝ) {F v r : ℝ} {q : ℕ}
    (hf : 0 < F) (hr : 0 ≤ r) (hq : r < (q:ℝ)*F)
    (hg : ∀ i j, i ≠ j → 2*F ≤ |c i-c j|) :
    (∑ i, exception28 v r (c i)) ≤ (q:ℝ) := by
  let s := univ.filter (fun i => |c i-v|≤r)
  have he (i) (hi : i ∈ s) := abs_le.mp (mem_filter.mp hi).2
  have h := line (s:=s) (K:=2*r) c (show 0 < 2*F by linarith) (by linarith)
    (fun i _ j _ => hg i j) (fun i hi j hj => by linarith [(he i hi).2,(he j hj).1])
  have ht : (s.card:ℝ) < (q:ℝ)+1 :=
    (mul_lt_mul_iff_of_pos_right hf).mp (by linarith)
  have ht' : s.card < q+1 := by exact_mod_cast ht
  unfold exception28
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change (s.card:ℝ) ≤ (q:ℝ)
  exact_mod_cast Nat.le_of_lt_succ ht'

theorem clipped_sum28 (c : ι → ℝ) (τ : Equiv.Perm ι) {F R v r : ℝ} {q : ℕ}
    (hf : 0 < F) (hr : 0 ≤ R) (ha : 0 ≤ r) (hq : r < (q:ℝ)*F)
    (hs : ∀ i, c (τ i) = -c i) (hg : ∀ i j, i ≠ j → 2*F ≤ |c i-c j|) :
    (∑ i, height28 R v r (c i)) ≤ ((Fintype.card ι : ℝ) + q) * R :=
  paired_bound28 τ _ (fun i => clipped28 R v * turn28 v r (c i))
    (fun i => exception28 v r (c i)) hr (exceptions28 c hf ha hq hg)
    (fun i => by rw [hs]; exact antipodes28 hr ha) (fun _ => le_rfl)

end RegularDissection.Frame
