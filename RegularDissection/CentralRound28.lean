import RegularDissection.CentralFlux28

open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct

abbrev Menu := Finset (Script × ℂ)
variable (G : Diagram) {I : Menu} {μ : Script × ℂ → ℝ}

/-- One pointwise transport identity. There is no repeated vertex or
    repeated edge restriction, and V may probe any target at once. -/
theorem transport {B : Set ℂ} (room : ∀ x ∈ B, ‖x‖ ≤ G.s)
    {i j : ℤ} (ref : (G.p:ℤ) ∣ j-i) (ok : ∀ w ∈ I, G.Usable w.1 w.2)
    {f : ℂ → ℝ} (source : ∀ x, f x ≠ 0 → x ∈ G.S i)
    (mass : ∀ x, f x ≠ 0 → 1/2 ≤ Z I μ (jump G j) B x)
    {U V : ℤ → ℂ → ℝ}
    (hu : ∀ a b : ℤ, (G.p:ℤ) ∣ b-a → U b=U a)
    (hv : ∀ a b : ℤ, (G.q:ℤ) ∣ b-a → V b=V a)
    {c : ℝ} {y : ℂ} (read : ∀ x, U i x = if x=y then c else 0) :
    let p := jump G j
    let F := scale I μ p B f
    ∑ w ∈ I, μ w * ∑' x, send p B F w x * G.flux (G.gradient U V) w.1 j x =
      (f y - push I μ p B F y)*c := by
  intro p F
  have b : f y - ∑ w ∈ I, μ w * (send p B F w y-send p B F w (y-p w)) =
      push I μ p B F y := cleared _ _ _ _ mass y
  rw [← b,sub_sub_cancel,Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  have a := point_test G (legal G room ref (ok w hw) source I μ) hu hv read
  rw [mul_assoc]
  exact congrArg (μ w * ·) a.tsum_eq

variable {m n : ℕ}
theorem spent (ok : ∀ w ∈ I, w.1.size=2^n ∧ G.Usable w.1 w.2)
    (pos : ∀ w ∈ I, 0 ≤ μ w) (B : Fin m → Set ℂ) (f : Fin m → ℂ → ℝ)
    {M : ℝ} (nn : 0 ≤ M) (bound : ∀ j x, |f j x| ≤ M) (a : ℤ) (b : ℂ) :
    let p := fun j : Fin m => jump G j.val
    let F := fun j => scale I μ (p j) (B j) (f j)
    ∑ w ∈ I, μ w * ∑' t : Fin m × ℂ,
        |send (p t.1) (B t.1) (F t.1) w t.2 * G.flux (hit m a b) w.1 t.1.val t.2| ≤
      (∑ w ∈ I, μ w)*(4*(2:ℝ)^n*(2*M)) := by
  intro p F
  refine G.table_price ok pos (f := fun w t => send (p t.1) (B t.1) (F t.1) w t.2)
    (by positivity) ?_ a b
  intro w _ t
  unfold send
  split
  · exact (norm_scale _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (bound _ _) (by norm_num))
  · rw [abs_zero]; positivity

end RegularDissection.Frame.Central
