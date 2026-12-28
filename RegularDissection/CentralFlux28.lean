import RegularDissection.CentralMass28
import RegularDissection.DirectBalance28

open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct

/-- The test at one source, with arbitrary periodic costs at the targets. -/
theorem point_test (G : Diagram) {i j : ℤ} {P : Script} {d y : ℂ}
    {F : ℂ → ℝ} (use : ∀ x, F x ≠ 0 → G.Runs i P j x (x+d))
    {U V : ℤ → ℂ → ℝ}
    (hu : ∀ a b : ℤ, (G.p:ℤ) ∣ b-a → U b=U a)
    (hv : ∀ a b : ℤ, (G.q:ℤ) ∣ b-a → V b=V a)
    {c : ℝ} (read : ∀ x, U i x = if x=y then c else 0) :
    HasSum (fun x => F x * G.flux (G.gradient U V) P j x)
      ((F y - F (y-d))*c) := by
  rw [sub_mul]
  have e : (fun x => F x * G.flux (G.gradient U V) P j x) =
      (fun x => (if x=y then F y*c else 0) - (if x=y-d then F (y-d)*c else 0)) := by
    funext x
    have a : (if x=y then F y*c else 0) = F x * U i x := by
      rw [read]; split
      · subst x; rfl
      · rw [mul_zero]
    have b : (if x=y-d then F (y-d)*c else 0) = F x * U i (x+d) := by
      simp only [read,← eq_sub_iff_add_eq]; split
      · subst x; rfl
      · rw [mul_zero]
    rw [a,b,← mul_sub]
    by_cases t : F x = 0
    · simp [t]
    rw [G.balance hu hv (use x t)]
  rw [e]
  exact (hasSum_ite_eq y (F y*c)).sub (hasSum_ite_eq (y-d) (F (y-d)*c))

def jump (G : Diagram) (j : ℤ) (w : Script × ℂ) := G.rot j w.2

theorem legal (G : Diagram) {B : Set ℂ} (room : ∀ x ∈ B, ‖x‖ ≤ G.s)
    {i j : ℤ} (ref : (G.p:ℤ) ∣ j-i) {w : Script × ℂ} (ok : G.Usable w.1 w.2)
    {f : ℂ → ℝ} (source : ∀ x, f x ≠ 0 → x ∈ G.S i)
    (I : Finset (Script × ℂ)) (μ : Script × ℂ → ℝ) :
    ∀ x, send (jump G j) B (scale I μ (jump G j) B f) w x ≠ 0 →
      G.Runs i w.1 j x (x + jump G j w) := by
  intro x h
  unfold send at h
  split at h
  · rename_i hx
    apply ok i j ref x _ (room _ hx)
    apply source x
    intro b
    exact h (by simp [scale,b])
  · exact (h rfl).elim

end RegularDissection.Frame.Central
