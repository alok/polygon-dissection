import RegularDissection.Inradius
import RegularDissection.FoldFix

/-! Reduction to exact coverage in an arbitrarily thick outer ring.
The step vector and its vertex translation are fixed before choosing the width. -/
noncomputable section
open Pentagon Filter Set
namespace RegularDissection.Blocks.Steps
variable {a b N : ℕ} [NeZero a] [NeZero b] (D : Steps a b)

def Rings : Prop :=
  ∀ l : ℝ, 0 < l → ∃ k : ℕ, 1 ≤ k ∧
    ∃ E, D.Collar (4*l*k) (enlarged (a*b) (4*l*k-l)) E

theorem from_collar (hN : 0 < N) (hp : D.VertexPeriod N) (hr : D.Rings) :
    CanDissect (a*b) (4*a) := by
  have hn : 3 ≤ a*b := D.layers.trans (Nat.le_mul_of_pos_left _ (by have := D.rows; omega))
  obtain ⟨c,hc⟩ := hp.margins
  obtain ⟨ρ,hρ,hball⟩ := central_ball hn
  apply D.sufficient
  intro d hd
  let m := d+3*c+‖D.v‖
  have hm : 0 ≤ m := by have := hc.nonneg; unfold m; positivity
  have h' : 0 < (N:ℝ)*ρ := by positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (m/((N:ℝ)*ρ))
  have hl' := (div_lt_iff₀ h').mp hL
  let l := (L:ℝ)*N
  have hL' : 0 < (L:ℝ) := lt_of_le_of_lt (by positivity) hL
  have hl : 0 < l := by unfold l; positivity
  have hbound : m ≤ l*ρ := by unfold l; rw [mul_assoc]; exact hl'.le
  obtain ⟨k,hk,E,hE⟩ := hr l hl
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hs : 3*l ≤ 4*l*k := by nlinarith
  exact ⟨_,by show 0 < 4*l*k; linarith,
    Wedge.initial hn hc hd hl hs rfl rfl (buffer hball hl (by linarith) hbound) hE⟩

end RegularDissection.Blocks.Steps
