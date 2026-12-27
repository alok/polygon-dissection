import RegularDissection.Oblique

/-! The two unit steps inside the fundamental sector make angles π/(2n)
and 3π/(2n) with the horizontal. -/

noncomputable section
open Pentagon
open OddFour (alpha)

namespace RegularDissection.Thirds
open Fan
variable {n : ℕ}

def phi (n : ℕ) : ℝ := alpha n / 2
def length (n : ℕ) : ℝ := (6 * Real.cos (phi n))⁻¹
def step (n : ℕ) (t : ℝ) : Plane := !₂[length n * Real.cos t, length n * Real.sin t]
def first (n : ℕ) := step n (phi n)
def last (n : ℕ) := step n (3 * phi n)
def vertical (n : ℕ) := step n (Real.pi/2)

theorem bounds (hn : 3 ≤ n) : 0 < phi n ∧ phi n ≤ Real.pi/6 := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  unfold phi alpha
  refine ⟨by positivity, ?_⟩
  have hp : Real.pi / n ≤ Real.pi/3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h
  linarith

theorem cos_pos (hn : 3 ≤ n) : 0 < Real.cos (phi n) := by
  obtain ⟨h,h'⟩ := bounds hn
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem length_pos (hn : 3 ≤ n) : 0 < length n :=
  inv_pos.mpr (mul_pos (by norm_num) (cos_pos hn))

theorem coordinates (hn : 3 ≤ n) :
    0 < first n 0 ∧ 0 < first n 1 ∧ 0 ≤ last n 0 ∧ 0 < last n 1 := by
  have hl := length_pos hn
  obtain ⟨h,h'⟩ := bounds hn
  exact ⟨mul_pos hl (cos_pos hn),
    mul_pos hl (Real.sin_pos_of_pos_of_lt_pi h (by linarith [Real.pi_pos])),
    mul_nonneg hl.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩),
    mul_pos hl (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))⟩

theorem area (hn : 3 ≤ n) : 0 < planeDet (first n) (last n) := by
  have he : planeDet (first n) (last n) =
      length n ^ 2 * Real.sin (3 * phi n - phi n) := by
    simp only [planeDet, first, last, step, plane_vec_zero, plane_vec_one, Real.sin_sub]
    ring
  rw [he, show 3*phi n - phi n = alpha n by unfold phi; ring]
  exact mul_pos (pow_pos (length_pos hn) _) (positive hn).2

theorem endpoint (hn : 3 ≤ n) :
    right n = 3 * (first n 0 + last n 0) ∧ height n = 3 * (first n 1 + last n 1) := by
  have hc := cos_pos hn
  have eq₁ : Real.cos (phi n) + Real.cos (3 * phi n) =
      2 * Real.cos (alpha n) * Real.cos (phi n) := by
    rw [show 3 * phi n = alpha n + phi n by unfold phi; ring]
    nth_rw 1 [show phi n = alpha n - phi n by unfold phi; ring]
    rw [Real.cos_add, Real.cos_sub]
    ring
  have eq₂ : Real.sin (phi n) + Real.sin (3 * phi n) =
      2 * Real.sin (alpha n) * Real.cos (phi n) := by
    rw [show 3 * phi n = alpha n + phi n by unfold phi; ring]
    nth_rw 1 [show phi n = alpha n - phi n by unfold phi; ring]
    rw [Real.sin_add, Real.sin_sub]
    ring
  simp only [right, height, first, last, step, plane_vec_zero, plane_vec_one, ← mul_add,
    eq₁, eq₂, length]
  constructor <;> field_simp <;> ring

theorem spin_step (i : Fin n) (t : ℝ) :
    spin i (step n t) = step n (2 * Real.pi * (i.val : ℝ) / n + t) := by
  apply Pentagon.Plane.ext <;> simp [step, spin, Real.cos_add, Real.sin_add] <;> ring

theorem reflect_step (n : ℕ) (t : ℝ) : reflectIsometry (step n t) = step n (-t) := by
  apply Pentagon.Plane.ext <;> simp [step]

theorem reflection (hn : 3 ≤ n) :
    spin (⟨1,by omega⟩ : Fin n) (reflectIsometry (first n)) = last n := by
  rw [first, reflect_step, spin_step, last]
  congr 1
  simp only [phi, alpha, Nat.cast_one]
  ring

theorem reflect_vertical (n : ℕ) : reflectLinear (vertical n) = -vertical n := by
  change reflectIsometry (vertical n) = _
  apply Pentagon.Plane.ext <;> simp [vertical, step]

theorem direction (hn : 3 ≤ n) (ho : Odd n) : Direction n (vertical n) (first n) := by
  let _ : NeZero n := ⟨by omega⟩
  have h : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨k,hk⟩ := ho
  rcases (show n = 4*(n/4)+1 ∨ n+1 = 4*(n/4+1) by omega) with he | he
  · let i : Fin n := ⟨n/4,by omega⟩
    have hr : (n : ℝ) = 4*i.val + 1 := by exact_mod_cast he
    have ht : 2 * Real.pi * (i.val : ℝ) / n + phi n = Real.pi/2 := by
      unfold phi alpha
      field_simp
      linarith only [hr]
    refine ⟨-i, Or.inl ?_⟩
    have he' : spin i (first n) = vertical n := by rw [first,spin_step,ht,vertical]
    rw [← he', spin_neg_spin]
  · let i : Fin n := ⟨n/4+1,by omega⟩
    have hr : (n : ℝ)+1 = 4*i.val := by exact_mod_cast he
    have ht : 2 * Real.pi * (i.val : ℝ) / n + Real.pi/2 = Real.pi + phi n := by
      unfold phi alpha
      field_simp
      linarith only [hr]
    refine ⟨i, Or.inr ?_⟩
    rw [vertical,spin_step,ht]
    apply Pentagon.Plane.ext <;> simp [step, first, Real.cos_add, Real.sin_add]

end RegularDissection.Thirds
