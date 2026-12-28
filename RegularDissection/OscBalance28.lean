import RegularDissection.OscPhysical28

open MeasureTheory Finset
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} (R : Schedule G) {j : ℤ} {f : ℂ → ℝ}

theorem finite_state {M C : ℝ} (bound : ∀ i x, |R.state j f i x| ≤ ceiling G M C i)
    (y : ℂ) : Summable (fun i => R.state j f i y) := by
  apply (summable_nat_add_iff 1).mp
  have h := ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 0.35)
    (by norm_num)).mul_left C).div_const (volume.real (body G))
  exact Summable.of_norm_bounded h (fun i => by
    rw [Real.norm_eq_abs]
    exact bound (i+1) y)

def testFlow (j : ℤ) (f : ℂ → ℝ) (u : ℤ → ℂ → ℝ) (i : ℕ) :=
  ∑ a ∈ (R.K i).paths, (R.K i).μ a * ∑' x,
    send (jump G j) (body G) ((R.K i).rowScale j (R.state j f i)) a x *
      G.flux u a.1 j x

theorem valid (source : ∀ x, f x ≠ 0 → x ∈ G.S j) (i : ℕ) :
    ∀ x, R.state j f i x ≠ 0 → x ∈ G.S j := by
  cases i with
  | zero => exact source
  | succ i =>
    intro x hx
    exact G.disk _ x (by linarith only [fits G (R.occupied j f i x hx),G.hs])

/-- Exact balance at every single source and target. All limits are
    absolutely convergent and no exceptional null set is discarded. -/
theorem at_vertex (av : Kernel.available G (R.region 0) j f)
    (source : ∀ x, f x ≠ 0 → x ∈ G.S j)
    {U V : ℤ → ℂ → ℝ}
    (hu : ∀ a b : ℤ, (G.p:ℤ) ∣ b-a → U b=U a)
    (hv : ∀ a b : ℤ, (G.q:ℤ) ∣ b-a → V b=V a)
    {c : ℝ} {y : ℂ} (read : ∀ x, U j x = if x=y then c else 0)
    (su : Summable (fun i => R.state j f i y)) :
    HasSum (R.testFlow j f (G.gradient U V)) (f y*c) := by
  have e : R.testFlow j f (G.gradient U V) =
      fun i => (R.state j f i y-R.state j f (i+1) y)*c := by
    funext i
    exact (R.K i).test (R.covered av i) (by simp) (R.valid source i) hu hv read
  rw [e]
  have t := (summable_nat_add_iff 1).mpr su
  have h := (su.hasSum.sub t.hasSum).mul_right c
  rw [su.tsum_eq_zero_add,add_sub_cancel_right] at h
  exact h

end RegularDissection.Frame.Central.Schedule
