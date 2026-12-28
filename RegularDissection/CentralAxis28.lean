import RegularDissection.CentralBody28
import RegularDissection.CentralRot28

open MeasureTheory Metric
open scoped Pointwise Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct

variable (G : Diagram) {B W : Set ℂ} {I : Menu} {E : Script × ℂ → Set ℂ} {w : ℝ}

theorem revisit (x : ℂ) (j : ℤ) : G.rot j (G.rot (-j) x) = x := by
  rw [← G.rot_shift,add_neg_cancel]
  simp [Diagram.rot,dir,turn]

theorem align (symm : ∀ j x, x ∈ B → G.rot j x ∈ B)
    (x : ℂ) (j : ℤ) (a : Script × ℂ) :
    x+jump G j a ∈ B ↔ -(G.rot (-j) (-x))+a.2 ∈ B := by
  have u := revisit G (-x) j
  have e : G.rot j (-(G.rot (-j) (-x))+a.2) = x+jump G j a := by
    rw [G.rot_add,show G.rot j (-(G.rot (-j) (-x))) = -(G.rot j (G.rot (-j) (-x)))
      from mul_neg _ _,u,neg_neg]
    rfl
  rw [← e]
  constructor
  · intro h
    have a := symm (-j) _ h
    rwa [← G.rot_shift,neg_add_cancel,show ∀ z, G.rot 0 z=z from
      fun z => by simp [Diagram.rot,dir,turn]] at a
  exact symm j _

theorem guard (h : Cells I Prod.snd w W E) (hb : IsCompact B) (cv : Convex ℝ B)
    (ball : closedBall 0 (G.s/2) ⊆ B) (hw : w ≤ G.s/200)
    (symm : ∀ j x, x ∈ B → G.rot j x ∈ B) (x : ℂ) (j : ℤ) :
    let z := Z I (mass E B) (jump G j) B x
    z ≤ 1.0201 ∧ (centred (G.rot (-j) (-x)) B ⊆ W → 0.9801 ≤ z) := by
  have a := h.sandwich hb cv (half_pos G.hs) ball (t:=0.01) (by norm_num)
    (by norm_num) (by linarith only [hw]) (align G symm x j)
  norm_num at a ⊢
  exact a

theorem second (cv : Convex ℝ B) (neg : ∀ x ∈ B, -x ∈ B)
    (symm : ∀ j x, x ∈ B → G.rot j x ∈ B) {x : ℂ} (hx : x ∈ B) (j : ℤ) :
    centred (G.rot (-j) (-x)) B ⊆ (2:ℝ) • B := by
  intro u hu
  have t := symm (-j) _ (neg x hx)
  change -(G.rot (-j) (-x))+u ∈ B at hu
  simpa only [add_neg_cancel_left] using twice cv t hu

theorem budget (h : Cells I Prod.snd w ((2:ℝ) • B) E)
    (pos : 0 < volume.real B) : ∑ i ∈ I, mass E B i = 4 := by
  rw [h.all_mass,dilated,mul_div_cancel_right₀ _ pos.ne']
  norm_num

end RegularDissection.Frame.Central
