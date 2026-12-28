import RegularDissection.OscLimit28
import RegularDissection.CentralPrice28
import RegularDissection.CentralStart28

open MeasureTheory Finset
open scoped Pointwise
noncomputable section
namespace RegularDissection.Frame.Central
open Direct

/-- The first region may be much larger. The subsequent tables only
    cover differences of points in the common convex body. -/
structure Schedule (G : Diagram) where
  start : ℕ
  region : ℕ → Set ℂ
  K : ∀ i, Kernel G (start+i) (region i)
  later : ∀ i, region (i+1) = (2:ℝ) • body G

namespace Schedule
variable {G : Diagram} (R : Schedule G) {f : ℂ → ℝ} {j : ℤ}

def state (j : ℤ) (f : ℂ → ℝ) : ℕ → ℂ → ℝ
  | 0 => f
  | i+1 => (R.K i).update j (state j f i)

theorem region_area (i : ℕ) : volume.real (R.region (i+1)) = 4*volume.real (body G) := by
  rw [R.later,dilated]
  norm_num

theorem occupied (j : ℤ) (f : ℂ → ℝ) (i : ℕ) (x : ℂ)
    (hx : R.state j f (i+1) x ≠ 0) : x ∈ body G := by
  classical
  by_contra h
  exact hx (by simp [state,Kernel.update,push,h])

theorem covered (support : Kernel.available G (R.region 0) j f) (i : ℕ) :
    Kernel.available G (R.region i) j (R.state j f i) := by
  cases i with
  | zero => exact support
  | succ i =>
    intro x hx
    rw [R.later]
    exact second G (body_convex G) (body_symmetric G) (body_rot G) (R.occupied j f i x hx) j

theorem keep (support : Kernel.available G (R.region 0) j f) (hf : Integrable f) (i : ℕ) :
    Integrable (R.state j f i) ∧
    (∫ x, R.state j f i x) = ∫ x, f x ∧
    (∫ x, |R.state j f i x|) ≤ ∫ x, |f x| := by
  induction i with
  | zero => exact ⟨hf,rfl,le_rfl⟩
  | succ i ih =>
    obtain ⟨a,b,c,_⟩ := (R.K i).step (R.covered support i) ih.1
    exact ⟨a,b.trans ih.2.1,c.trans ih.2.2⟩

theorem accumulated (support : Kernel.available G (R.region 0) j f)
    {d : ℝ} (hd : 0 < d) (small : d ≤ G.s/2) (hi : Integrable (osc d f))
    {M : ℕ → ℝ} (i : ℕ) (bound : ∀ l < i, ∀ x, |R.state j f l x| ≤ M l) :
    Integrable (osc d (R.state j f i)) ∧
    (∫ x, osc d (R.state j f i) x) ≤
      (∫ x, osc d f x) + (160000/9801) * (∑ l ∈ range i, M l * volume.real (R.region l)) *
        (d/G.s) := by
  induction i with
  | zero => simpa only [state,range_zero,sum_empty,mul_zero,zero_mul,add_zero,le_refl,and_true] using hi
  | succ i ih =>
    obtain ⟨h,v⟩ := ih (fun l hl => bound l (by omega))
    obtain ⟨a,b⟩ := (R.K i).variation (R.covered support i) (bound i (by omega)) hd small h
    refine ⟨a,b.trans ?_⟩
    rw [sum_range_succ]
    linarith only [v]

end Schedule
end RegularDissection.Frame.Central
