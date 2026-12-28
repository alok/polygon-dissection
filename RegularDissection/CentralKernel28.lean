import RegularDissection.CentralSides28
import RegularDissection.CentralL128

open MeasureTheory Metric
open scoped Pointwise Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct

/-- Data obtained by assigning each displacement in W to a feasible
    script. The support need only meet the inverse translates below. -/
structure Kernel (G : Diagram) (n : ℕ) (W : Set ℂ) where
  paths : Menu
  E : Script × ℂ → Set ℂ
  w : ℝ
  small : w ≤ G.s/200
  actual : ∀ a ∈ paths, a.1.size = 2^n ∧ G.Usable a.1 a.2
  parts : Cells paths Prod.snd w W E

namespace Kernel
variable {G : Diagram} {n : ℕ} {W : Set ℂ} (K : Kernel G n W)

def μ := mass K.E (body G)
def rowScale (j : ℤ) (f : ℂ → ℝ) := scale K.paths K.μ (jump G j) (body G) f
def update (j : ℤ) (f : ℂ → ℝ) := push K.paths K.μ (jump G j) (body G) (K.rowScale j f)
def available (G : Diagram) (W : Set ℂ) (j : ℤ) (f : ℂ → ℝ) :=
  ∀ x, f x ≠ 0 → centred (G.rot (-j) (-x)) (body G) ⊆ W

theorem positive (a) : 0 ≤ K.μ a := div_nonneg measureReal_nonneg (body_area G).le

theorem capacity {j : ℤ} {f : ℂ → ℝ} (support : available G W j f)
    (x : ℂ) (nonzero : f x ≠ 0) :
    0.9801 ≤ Z K.paths K.μ (jump G j) (body G) x :=
  (guard G K.parts (body_compact G) (body_convex G) (ball_in G)
    K.small (body_rot G) x j).2 (support x nonzero)

theorem enough {j : ℤ} {f : ℂ → ℝ} (support : available G W j f)
    (x : ℂ) (nonzero : f x ≠ 0) :
    1/2 ≤ Z K.paths K.μ (jump G j) (body G) x :=
  le_trans (by norm_num) (K.capacity support x nonzero)

theorem step {j : ℤ} {f : ℂ → ℝ} (support : available G W j f) (hf : Integrable f) :
    Integrable (K.update j f) ∧ (∫ y, K.update j f y) = ∫ x, f x ∧
    (∫ y, |K.update j f y|) ≤ (∫ x, |f x|) ∧
    (∀ y, K.update j f y ≠ 0 → y ∈ body G) := by
  have h := (body_compact G).measurableSet
  have a := conserve h hf (K.enough support)
  refine ⟨a.1,a.2,contraction h hf (K.enough support) (fun i _ => K.positive i),?_⟩
  intro y hy
  by_contra b
  exact hy (by simp [update,push,b])

theorem test {j i : ℤ} {f : ℂ → ℝ} (support : available G W j f)
    (ref : (G.p:ℤ) ∣ j-i) (source : ∀ x, f x ≠ 0 → x ∈ G.S i)
    {U V : ℤ → ℂ → ℝ}
    (hu : ∀ a b : ℤ, (G.p:ℤ) ∣ b-a → U b=U a)
    (hv : ∀ a b : ℤ, (G.q:ℤ) ∣ b-a → V b=V a)
    {c : ℝ} {y : ℂ} (read : ∀ x, U i x = if x=y then c else 0) :
    ∑ a ∈ K.paths, K.μ a * ∑' x, send (jump G j) (body G) (K.rowScale j f) a x *
      G.flux (G.gradient U V) a.1 j x = (f y-K.update j f y)*c :=
  transport G (fun _ h => fits G h) ref (fun a ha => (K.actual a ha).2) source
    (K.enough support) hu hv read

end Kernel
end RegularDissection.Frame.Central
