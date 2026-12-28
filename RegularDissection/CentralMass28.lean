import RegularDissection.TinyUniform28

open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
variable {ι : Type*} (I : Finset ι) (μ : ι → ℝ) (p : ι → ℂ) (B : Set ℂ)

/-- Each cell of parameter space contributes its normalised area. -/
def Z (x : ℂ) := ∑ i ∈ I, if x+p i ∈ B then μ i else 0

def push (f : ℂ → ℝ) (y : ℂ) :=
  if y ∈ B then ∑ i ∈ I, μ i*f (y-p i) else 0

def send (f : ℂ → ℝ) (i : ι) (x : ℂ) :=
  if x+p i ∈ B then f x else 0

theorem row (f : ℂ → ℝ) (x : ℂ) :
    ∑ i ∈ I, μ i * send p B f i x = Z I μ p B x * f x := by
  rw [Z,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold send
  split <;> simp

theorem column (f : ℂ → ℝ) (y : ℂ) :
    ∑ i ∈ I, μ i * send p B f i (y-p i) = push I μ p B f y := by
  by_cases h : y ∈ B <;> simp [push,send,h]

def scale (f : ℂ → ℝ) (x : ℂ) := f x / max (1/2) (Z I μ p B x)

theorem norm_scale (f : ℂ → ℝ) (x : ℂ) : |scale I μ p B f x| ≤ 2*|f x| := by
  have a : 1/2 ≤ max (1/2) (Z I μ p B x) := le_max_left _ _
  have b := mul_le_mul_of_nonneg_left a (abs_nonneg (f x))
  rw [scale,abs_div,abs_of_pos (show (0:ℝ) < max (1/2) (Z I μ p B x) by linarith)]
  exact (div_le_iff₀ (by linarith)).mpr (by linarith only [b])

/-- A lower bound for Z is only needed at the nonzero sources. -/
theorem remove {f : ℂ → ℝ} (h : ∀ x, f x ≠ 0 → 1/2 ≤ Z I μ p B x)
    (x : ℂ) : Z I μ p B x * scale I μ p B f x = f x := by
  by_cases hx : f x = 0
  · simp [scale,hx]
  have b := h x hx
  rw [scale,max_eq_right b,mul_div_cancel₀ _ (show Z I μ p B x ≠ 0 by linarith)]

theorem cleared {f : ℂ → ℝ} (h : ∀ x, f x ≠ 0 → 1/2 ≤ Z I μ p B x)
    (y : ℂ) :
    let F := scale I μ p B f
    f y - ∑ i ∈ I, μ i * (send p B F i y - send p B F i (y-p i)) =
      push I μ p B F y := by
  intro F
  simp only [mul_sub,Finset.sum_sub_distrib,row,column]
  rw [show Z I μ p B y * F y = f y from remove I μ p B h y]
  ring

/-- No fixed cutoff is needed if the error is already small relative to
    available mass. Zero denominators are then confined to zero sources. -/
theorem relative {f : ℂ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x, |f x| ≤ C * Z I μ p B x) (x : ℂ) :
    Z I μ p B x * (f x/Z I μ p B x) = f x ∧ |f x/Z I μ p B x| ≤ C := by
  have a := h x
  by_cases b : Z I μ p B x = 0
  · rw [b,mul_zero] at a
    simp [b,abs_nonpos_iff.mp a,hc]
  rw [mul_div_cancel₀ _ b,abs_div]
  exact ⟨rfl,(div_le_iff₀ (abs_pos.mpr b)).mpr
    (a.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc))⟩

end RegularDissection.Frame.Central
