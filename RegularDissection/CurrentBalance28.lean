import RegularDissection.CurrentAverage28
import RegularDissection.CurrentLocal28

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.IntegerPath
open Direct Central Central.Schedule
variable {G : Diagram} {m : ℕ} [NeZero m] {P Q : Sheet}
  {s : Fin m → ℂ → ℤ} {v : Fin m → ℂ → ℝ} {ε : ℝ}

/-- Only the endpoint pieces, no intermediate points or paths. -/
def Good (G : Diagram) (m : ℕ) (P Q : Sheet) (x : ℂ) : Prop :=
  (∀ i, orbit G m P i x = if x ∈ G.S i then 1 else 0) ∧
  (∀ i, orbit G m Q i x = if x ∈ G.B i then 1 else 0)

def defect (G : Diagram) (s : Fin m → ℂ → ℤ) (v : Fin m → ℂ → ℝ)
    (a : Fin m) (x : ℂ) : ℝ := (spread G s a x:ℝ)-v a x

theorem Cycle.layers (c : Cycle G m)
    (row : ∀ i x, (∑ a ∈ labels m G.p i, s a x)=P i x)
    (col : ∀ i x, (∑ a ∈ labels m G.q i, s a (x-ray G.z G.t a.val))=Q i x)
    (flow : UnitFlow G m ε v) {x : ℂ} (h : Good G m P Q x) :
    (∀ i, (∑ a ∈ labels m G.p i, defect G s v a x)=0) ∧
    (∀ i, (∑ a ∈ labels m G.q i, defect G s v a (x-ray G.z G.t a.val))=0) := by
  constructor <;> intro i <;> unfold defect <;> rw [sum_sub_distrib,← Int.cast_sum]
  · rw [c.spread_rows row,h.1,flow.2.1]
    split <;> norm_num
  rw [c.spread_cols col,h.2,flow.2.2]
  split <;> norm_num

theorem Cycle.mean (c : Cycle G m) (s : Fin m → ℂ → ℤ) (v : Fin m → ℂ → ℝ)
    (int : ∀ a, Integrable (defect G s (Central.symm G v) a))
    (rows : ∀ᵐ x : ℂ, ∀ i, (∑ a ∈ labels m G.p i, defect G s (Central.symm G v) a x)=0)
    (a : Fin m) : (∫ x, defect G s (Central.symm G v) a x) = 0 := by
  let D := defect G s (Central.symm G v)
  have reg : Central.symm G D = D := by
    funext b x
    have f (j : Fin m) : Central.symm G v (j+b) (G.rot j.val x)=Central.symm G v b x := by
      unfold Central.symm
      simp_rw [c.rot_sum,← add_assoc]
      exact congrArg ((m:ℝ)⁻¹ * ·) (Equiv.sum_comp (Equiv.addRight j) (fun i => v (i+b) (G.rot i.val x)))
    change (m:ℝ)⁻¹ * (∑ j : Fin m, D (j+b) (G.rot j.val x)) = D b x
    simp_rw [D,defect,c.spread_fixed,f]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne m)]
  have zero : (∫ x, ∑ i, D i x)=0 := by
    refine (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [rows] with x hx
    exact labels_zero _ hx
  have e := symm_mean (f:=D) G int a
  rw [reg,zero,mul_zero] at e
  exact e

end RegularDissection.Frame.IntegerPath
