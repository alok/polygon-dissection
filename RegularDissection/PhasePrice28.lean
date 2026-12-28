import RegularDissection.PhaseCount28

open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Phase28

variable {N : ℕ} {T : Data N} {i : ℕ} {x : ℂ} {R d : ℝ}
    {S : Finset (Visit N)} {arc : ℂ → ℕ → ℝ}

theorem Visible.mass (h : Visible T x i S arc R d) (hd : 0 < d) (hr : 0 ≤ R) :
    (S.card:ℝ)*d ≤ 2*N*(2*R+d) := by
  have hs : S.card = ∑ s : Fin N × Bool, (S.filter (fun u => key u=s)).card := by
    simpa using (sum_fiberwise S (key (N:=N)) (fun _ => (1:ℕ))).symm
  rw [hs,Nat.cast_sum,sum_mul]
  apply le_trans (sum_le_sum (fun s _ => h.per_attempt hd hr s))
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  push_cast
  exact le_of_eq (by ring)

/-- A single bound for any number of principal moves and correction batches.
    The number of candidate centres is retained in the proof. -/
theorem Visible.ratio {D h L C b v : ℝ} (hd : 0 < D) (hh : 0 < h)
    (ht : 2400*h ≤ D) (hl : 0.16*D ≤ L*h)
    (hc : 0 < C) (hb : 0 < b) (hv : 0 ≤ v)
    (price : 2*v+b/2400 < C*b*0.16) (hn : 0 < N)
    (g : Visible T x i S arc (v*D) (b*h)) :
    (S.card:ℝ) < 2*N*C*L := by
  have h₁ := g.mass (by positivity) (by positivity)
  have lt : 2*(v*D)+b*h < C*L*(b*h) := by
    linarith only [mul_lt_mul_of_pos_right price hd,mul_le_mul_of_nonneg_left ht hb.le,
      mul_le_mul_of_nonneg_left hl (mul_nonneg hc.le hb.le)]
  apply (mul_lt_mul_iff_of_pos_right (show 0 < b*h by positivity)).mp
  apply lt_of_le_of_lt h₁
  have hg := mul_lt_mul_of_pos_left lt (by positivity : 0 < 2*(N:ℝ))
  linarith only [hg]

theorem single_price {T : Data 32} {E : Data 1} {D h L : ℝ}
    {S : Finset (Visit 32)} {U : Finset (Visit 1)}
    (hd : 0 < D) (hh : 0 < h) (ht : 2400*h ≤ D) (hl : 0.16*D ≤ L*h)
    (g : Visible T x i S arc (0.080*D) (0.938*h))
    (e : Visible E x i U arc (0.09*D) (0.897*h)) :
    (S.card:ℝ) < 64*1.07*L ∧ (U.card:ℝ) < 2*1.26*L := by
  constructor
  · have hc := g.ratio (C:=1.07) hd hh ht hl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide)
    norm_num at hc ⊢
    exact hc
  · have hc := e.ratio (C:=1.26) hd hh ht hl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide)
    norm_num at hc ⊢
    exact hc

/-- A common interval test for the four signed direction ranges. -/
theorem split_angles {a g H G : ℕ} {h lo hi : ℝ} (hh : 0 < h)
    (hl : 0 < lo) (hH : lo ≤ H*h ∧ H*h ≤ hi) (hG : lo ≤ G*h ∧ G*h ≤ hi)
    (h₁ : hi-lo < g*h) (h₂ : g*h < 2*lo) (h₃ : g*h+2*hi < a*h) :
    separated a g H G := by
  have lt (x y : ℕ) (hxy : (x:ℝ)*h < y*h) : x < y := by
    have := (mul_lt_mul_iff_of_pos_right hh).mp hxy
    exact_mod_cast this
  have hm : ((max H G:ℕ):ℝ)*h ≤ hi := by
    rcases le_total H G with h|h
    · rw [max_eq_right h]; exact hG.2
    · rw [max_eq_left h]; exact hH.2
  push_cast at hm
  unfold separated
  refine ⟨lt _ _ ?_,lt _ _ ?_,lt _ _ ?_,lt _ _ ?_,lt _ _ ?_,lt _ _ ?_⟩ <;>
    push_cast <;> linarith

end RegularDissection.Frame.Phase28
