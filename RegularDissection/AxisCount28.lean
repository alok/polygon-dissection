import RegularDissection.AxisSlots28

open Finset
open scoped Classical
namespace RegularDissection.Frame.Phase28

variable {N p f : ℕ} {T : Data N} {U : Finset (Visit N)}
    {lo hi β₀ β₁ ε φ R d : ℝ} {x : ℂ} {i : ℕ} {arc : ℂ → ℕ → ℝ}

theorem along_axis (L : Layout T U p f)
    (hs : β₁+ε < lo) (hg : hi-lo+2*ε < 2*β₀) (ha : Fits T U φ lo hi β₀ β₁ ε)
    (v : Visible T x i U arc R d) (hd : 0 < d) (hr : 0 ≤ R)
    {K : ℕ} (hk : 2*R < K*d) : U.card ≤ 2*(p+f)*K := by
  have cap (s : Fin N × Bool) : (U.filter (fun u => key u=s)).card ≤ K := by
    have ht : ((U.filter (fun u => key u=s)).card:ℝ) < (K:ℝ)+1 :=
      (mul_lt_mul_iff_of_pos_right hd).mp (by linarith only [v.per_attempt hd hr s,hk])
    have hs : (U.filter (fun u => key u=s)).card < K+1 := by exact_mod_cast ht
    exact Nat.le_of_lt_succ hs
  rw [fiber_count U]
  apply (sum_le_sum (fun s _ => cap s)).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (keys L hs hg ha)

/-- The nonintegral version is useful when one block is not enough. -/
theorem axis_mass (L : Layout T U p f)
    (hs : β₁+ε < lo) (hg : hi-lo+2*ε < 2*β₀) (ha : Fits T U φ lo hi β₀ β₁ ε)
    (v : Visible T x i U arc R d) (hd : 0 < d) (hr : 0 ≤ R) :
    (U.card:ℝ)*d ≤ 2*((p:ℝ)+f)*(2*R+d) := by
  rw [fiber_count U,Nat.cast_sum,sum_mul]
  apply (sum_le_sum (fun s _ => v.per_attempt hd hr s)).trans
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast keys L hs hg ha

/-- A single fixed physical angle. It is not the angle at the guessed
    endpoint, which could change with the slot or its jump. -/
noncomputable def physicalAngle (arg : ℂ → ℝ) (T : Data N) (x : ℂ) (i : ℕ) :=
  let v := T.ray (i % (T.q*T.a))
  arg (v / (x+v))

def deviations (T : Data N) (U : Finset (Visit N)) (φ lo hi β₀ β₁ ε : ℝ) :=
  ∀ u ∈ U, T.batch u.slot = false → ∃ θ β : ℝ,
    (lo ≤ θ ∧ θ ≤ hi) ∧ (β₀ ≤ β ∧ β ≤ β₁) ∧ |φ-bearing u.axis u.last θ β| ≤ ε

theorem deviations.fits (h : deviations T U φ lo hi β₀ β₁ ε) :
    Fits T U φ lo hi β₀ β₁ ε := by
  intro u hu hm
  obtain ⟨_,_,ht,hb,he⟩ := h u hu hm
  exact to_sector ht hb he

theorem double_local {D : ℝ} (L : Layout T U 7 2)
    (ha : deviations T U φ 0.36 0.78 0.227 0.229 0.016)
    (g : Visible T x i U arc (0.148*D) (0.315*D)) (hd : 0 < D) :
    U.card ≤ 18 :=
  along_axis L (by norm_num) (by norm_num) ha.fits g (by positivity) (by positivity)
    (K:=1) (by norm_num; linarith)

theorem thirty_two {D : ℝ} {α : Type*} {E : Data 1}
    {S : Finset α} {event : α → Visit 1} {path : α → Road}
    (arg : ℂ → ℝ) (L : Layout T U 7 2)
    (ha : deviations T U (physicalAngle arg T x i) 0.36 0.78 0.227 0.229 0.016)
    (g : Visible T x i U arc (0.148*D) (0.315*D))
    (e : Entry E x i S event path arc (1.011*D) (0.315*D)) (hd : 0 < D) :
    U.card + entries S event false + entries S event true ≤ 32 := by
  have bound (b) : entries S event b ≤ 7 := by
    have ht : (entries S event b:ℝ)*(0.315*D) ≤ 2*(1.011*D)+0.315*D :=
      e.classes (by positivity) (by positivity) b
    have h8 : (entries S event b:ℝ) < 8 :=
      (mul_lt_mul_iff_of_pos_right hd).mp (by linarith)
    have h8' : entries S event b < 8 := by exact_mod_cast h8
    omega
  exact Nat.add_le_add (Nat.add_le_add (double_local L ha g hd) (bound false)) (bound true)

/-- Larger ratios: allow two separate correction slots for each of
    two letters, one for each of the other twelve, with entrance apart. -/
theorem high_ratio (L : Layout T U 7 16)
    (ha : deviations T U φ 0.34 0.78 0.25 0.25 0.01)
    (v : Visible T x i U arc R d) (hd : 0 < d) (hr : 0 ≤ R)
    {K : ℕ} (hk : 2*R < K*d) : U.card ≤ 46*K :=
  along_axis L (by norm_num) (by norm_num) ha.fits v hd hr hk

end RegularDissection.Frame.Phase28
