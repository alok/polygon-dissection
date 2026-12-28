import RegularDissection.CentralBand28
import RegularDissection.CentralRound28

open MeasureTheory Metric
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct

variable (G : Diagram) {I : Menu} {w : ℝ} {W : Set ℂ} {E : Script × ℂ → Set ℂ}

theorem location (x : ℂ) (j : ℤ) (a : Script × ℂ) :
    ‖x + jump G j a‖ = ‖a.2 - G.rot (-j) (-x)‖ := by
  rw [← G.rot_norm j (a.2 - G.rot (-j) (-x)),G.rot_sub,← G.rot_shift,add_neg_cancel]
  have e : G.rot 0 (-x) = -x := by simp [Diagram.rot,dir,turn]
  rw [e,sub_neg_eq_add,add_comm]; rfl

theorem weight_bounds (h : Cells I Prod.snd w W E) (hw : 0 ≤ w)
    (small : w ≤ G.s/100) (x : ℂ) (j : ℤ) :
    let z := Z I (weight E G.s) (jump G j) (closedBall 0 G.s) x
    z ≤ 1.0201 ∧
    (closedBall (G.rot (-j) (-x)) (G.s-w) ⊆ W → 0.9801 ≤ z) := by
  intro z
  obtain ⟨l,r⟩ := h.band G.hs hw (location G x j)
  have k : 0 < G.s^2 := pow_pos G.hs _
  constructor
  · apply (mul_le_mul_iff_of_pos_right k).mp
    have t : (G.s+w)^2 ≤ (1.01*G.s)^2 :=
      pow_le_pow_left₀ (add_nonneg G.hs.le hw) (by linarith only [small]) 2
    exact l.trans (t.trans (by apply le_of_eq;ring))
  · intro cover
    apply (mul_le_mul_iff_of_pos_right k).mp
    have d := r (by linarith only [G.hs,small]) cover
    have t : (0.99*G.s)^2 ≤ (G.s-w)^2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) G.hs.le) (by linarith only [small]) 2
    exact le_trans (by apply le_of_eq;ring) (t.trans d)

theorem tighter {ι : Type*} {I : Finset ι} {p : ι → ℂ} {B : Set ℂ} {μ : ι → ℝ}
    {f : ℂ → ℝ} {x : ℂ} (h : f x ≠ 0 → 0.9801 ≤ Z I μ p B x) :
    |scale I μ p B f x| ≤ (10000/9801) * |f x| := by
  by_cases t : f x = 0
  · simp [t,scale]
  have b := (h t).trans (le_max_right (1/2) _)
  have a := mul_le_mul_of_nonneg_left b (abs_nonneg (f x))
  rw [scale,abs_div,abs_of_pos (show (0:ℝ) < max (1/2) (Z I μ p B x) by linarith)]
  exact (div_le_iff₀ (by linarith)).mpr (by linarith only [a])

end RegularDissection.Frame.Central
