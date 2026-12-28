import RegularDissection.OscLinear28
open Finset
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m : ℕ} {R : Schedule G} {f : Fin m → ℂ → ℝ} {P : ℝ}

/-- Test the sum of the actual edge corrections, rather than the
    separate limits of the different reference flows. -/
theorem Routed.pairing (h : R.Routed f P) (c : Fin m → ℝ) (b : Fin m → ℂ)
    (d : Fin m → ℝ) (y : ℂ)
    {U V : ℤ → ℂ → ℝ}
    (hu : ∀ i j : ℤ, (G.p:ℤ) ∣ j-i → U j=U i)
    (hv : ∀ i j : ℤ, (G.q:ℤ) ∣ j-i → V j=V i)
    (read : ∀ j : Fin m, ∀ x, U j.val x = if x=y then d j else 0)
    (expand : G.gradient U V =
      fun k x => ∑ a : Fin m, c a * hit m a.val (b a) k x) :
    ∑ a : Fin m, c a * R.correction f a.val (b a) = ∑ j, f j y*d j := by
  obtain ⟨M,C,lim⟩ := h.bound
  have v : HasSum (R.row f (G.gradient U V)) (∑ j, f j y*d j) := by
    unfold row
    exact hasSum_sum (f:=fun j : Fin m => R.testFlow j.val (f j) (G.gradient U V))
      (fun j _ => R.at_vertex (h.available j) (h.valid j) hu hv (read j)
        (R.finite_state (lim j) y))
  rw [expand] at v
  have t : HasSum (fun i => ∑ a : Fin m, c a * R.row f (hit m a.val (b a)) i)
      (∑ a : Fin m, c a * R.correction f a.val (b a)) := by
    exact hasSum_sum (f:=fun a : Fin m => fun i => c a * R.row f (hit m a.val (b a)) i)
      (fun a _ => ((h.absolute a.val (b a)).1.hasSum.mul_left (c a)))
  rw [show R.row f (fun k x => ∑ a : Fin m, c a * hit m a.val (b a) k x) =
      fun i => ∑ a : Fin m, c a * R.row f (hit m a.val (b a)) i from
      funext (h.linearity c b)] at v
  exact t.unique v

end RegularDissection.Frame.Central.Schedule
