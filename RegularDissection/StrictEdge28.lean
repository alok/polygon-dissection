import RegularDissection.StrictBlock28

noncomputable section
open Finset
open scoped Classical
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m N : ℕ} {u : Fin m → ℂ → ℝ} {ε : ℝ}

/-- Only the row equation and the lower bounds are used. The marked
    direction may or may not be in the block found by rounding. -/
theorem UnitFlow.upper (flow : UnitFlow G m ε u) (pos : 0 ≤ ε)
    (hp : G.p ∣ m) (ht : (m:ℝ)*G.t = 2*Real.pi)
    (fit : ((N:ℝ)+1)*‖G.z‖*(G.p*G.t) ≤ 5*G.s)
    (a : Fin m) {x : ℂ} (src : x ∈ G.S a.val) (small : ‖x‖ ≤ 2*‖G.z‖) :
    u a x + N*ε ≤ 1 := by
  obtain ⟨U,n,sub,valid⟩ := legal_block hp ht fit _ src small
  have card : N ≤ (U.erase a).card := by
    by_cases w : a ∈ U
    · rw [card_erase_of_mem w,n]; omega
    · rw [erase_eq_of_notMem w,n]; omega
  have mem : a ∈ labels m G.p a.val := by simp [labels]
  have lo : (N:ℝ)*ε ≤ ∑ b ∈ U.erase a, u b x := by
    calc
      _ ≤ ((U.erase a).card:ℝ)*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast card) pos
      _ = ∑ _b ∈ U.erase a, ε := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro b hb
        simpa only [ite_eq_left (valid b (mem_of_mem_erase hb))] using flow.1 b x
  have rest : ∑ b ∈ U.erase a, u b x ≤ ∑ b ∈ (labels m G.p a.val).erase a, u b x := by
    apply sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ sub)
    intro b _ _
    have hb := flow.1 b x
    split at hb
    · exact pos.trans hb
    · exact hb.ge
  have h := flow.2.1 a.val x
  rw [ite_eq_left src,← sum_erase_add _ _ mem] at h
  linarith only [lo,rest,h]

theorem UnitFlow.strict (flow : UnitFlow G m ε u) (pos : 0 ≤ ε)
    (hp : G.p ∣ m) (ht : (m:ℝ)*G.t = 2*Real.pi) (fine : G.err ≤ G.s/104)
    (a : Fin m) {x : ℂ} (legal : G.edge a.val x (x+ray G.z G.t a.val))
    (small : ‖x‖ ≤ 2*‖G.z‖) : ε ≤ u a x ∧ u a x ≤ 1 - 1039*ε := by
  have fit : ((1039:ℕ)+1:ℝ)*‖G.z‖*(G.p*G.t) ≤ 5*G.s := by
    unfold Diagram.err at fine
    have q := mul_nonneg (norm_nonneg G.z) (mul_pos (Nat.cast_pos.mpr G.hq) G.ht).le
    norm_num
    linarith only [fine,q]
  have h := flow.upper (N:=1039) pos hp ht fit a legal.1 small
  norm_num at h
  exact ⟨by simpa only [ite_eq_left legal] using flow.1 a x,by linarith⟩

end RegularDissection.Frame.Central.Schedule
