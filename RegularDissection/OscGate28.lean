import RegularDissection.OscSplit28
import RegularDissection.OscSum28

open Metric Finset MeasureTheory
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
variable {ι : Type*} {I : Finset ι} {μ : ι → ℝ} {r : ℝ}
  {p : ι → ℂ} {B : Set ℂ} {f F : ℂ → ℝ} {M U : ℝ}

def chi (B : Set ℂ) (x : ℂ) : ℝ := if x ∈ B then 1 else 0

theorem chi_bound (B : Set ℂ) (x : ℂ) : |chi B x| ≤ 1 := by
  unfold chi
  split <;> norm_num

theorem send_bound (p : ι → ℂ) (B : Set ℂ) (bF : ∀ x, |F x| ≤ M)
    (i : ι) (x : ℂ) : |send p B F i x| ≤ M := by
  unfold send
  split
  · exact bF x
  · rw [abs_zero]
    exact (abs_nonneg _).trans (bF x)

theorem row_spread (hr : 0 < r) (pos : ∀ i ∈ I, 0 ≤ μ i)
    (bf : ∀ x, |f x| ≤ U) (bF : ∀ x, |F x| ≤ M)
    (eq : ∀ x, Z I μ p B x * F x = f x) (x : ℂ) :
    ∑ i ∈ I, μ i * osc r (send p B F i) x ≤
      osc r f x + 2*M * ∑ i ∈ I, μ i * osc r (chi B) (x+p i) := by
  let h := fun i t => chi B (t+p i)
  have he : send p B F = fun i t => h i t * F t := by
    funext i t
    simp only [send,h,chi]
    split <;> simp
  have hx (t) := (row I μ p B F t).trans (eq t)
  rw [he]
  simp only [he] at hx
  have a : ∀ i t, 0 ≤ h i t := by
    intro i t
    simp only [h,chi]
    split <;> norm_num
  have b : ∀ i t, |h i t| ≤ 1 := fun i t => chi_bound B (t+p i)
  refine (split_spread (D:=ball x r) (nonempty_ball.mpr hr) pos a b bf bF hx).trans ?_
  simp only [← show ∀ i, osc r (h i) x = osc r (chi B) (x+p i) from
    fun i => shift_osc r (chi B) (p i) x]
  exact le_rfl

end RegularDissection.Frame.Central
