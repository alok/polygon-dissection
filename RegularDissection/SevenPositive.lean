import RegularDissection.SevenShape
import RegularDissection.SevenData

/-! All orientation tests use only 0 < re r < 1 and 0 < im r. -/
noncomputable section
open Pentagon
open OddFour (root)
open scoped ComplexConjugate
namespace RegularDissection.Seven
open Glide

def first (w : ℝ) (z : Seed) : ℝ := z.c-z.e+w*z.b+(w*w-1)*z.a
def second (w : ℝ) (z : Seed) : ℝ := z.d+w*z.e-z.b-w*z.a

def det (w : ℝ) (a b c : Seed) :=
  (first w b-first w a)*(second w c-second w a) -
    (second w b-second w a)*(first w c-first w a)

theorem coordinates {r : ℂ} (hr : r*conj r = 1) (z : Seed) :
    pt r z = (first (2*r.re) z : ℂ) + (second (2*r.re) z : ℂ)*r := by
  have h : ((2*r.re:ℝ):ℂ) = r + conj r := by
    rw [Complex.add_conj]
  unfold first second
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one,
    Complex.ofReal_intCast,Complex.ofReal_ofNat]
  push_cast at h
  simp only [h,pt]
  linear_combination (-(z.e:ℂ)-z.a)*hr

theorem oriented {r : ℂ} (hr : r*conj r = 1) (a b c : Seed) :
    side (pt r a) (pt r b) (pt r c) = det (2*r.re) a b c * r.im := by
  rw [coordinates hr,coordinates hr,coordinates hr,side,area,det]
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

set_option maxHeartbeats 1600000 in
theorem determinants {w : ℝ} (hp : 0 < w) (hl : w < 2) :
    ∀ x ∈ seven, 0 < det w x.1 x.2.1 x.2.2 := by
  simp only [seven,block1,block2,block3,block4,block5,block6,block7,
    List.forall_mem_append,List.forall_mem_cons]
  refine ⟨⟨⟨⟨⟨⟨⟨?_,?_,?_,?_⟩,⟨?_,?_⟩⟩,⟨?_,?_,?_⟩⟩,?_⟩,⟨?_,?_,?_⟩⟩,⟨?_,?_,?_⟩⟩,?_⟩ <;>
    norm_num [det,first,second] <;> linarith

def step (n : ℕ) : Circle := Circle.exp (2*Real.pi/n)

theorem step_eq (n : ℕ) : (step n:ℂ) = root n := by
  rw [step,Circle.coe_exp,← pow_one (root n),OddFour.root_pow,Nat.cast_one,mul_one]

theorem good {n : ℕ} (hn : 4 < n) : positive (root n) seven := by
  have hp : 0 < (root n).im := by
    have h := positive_wedge (show 3 ≤ n by omega)
    rw [side_cycle] at h
    simpa [side,area] using h
  have h₀ : 0 < (root n).re := by
    rw [← pow_one (root n),OddFour.root_re]
    have hn' : (4:ℝ) < n := by exact_mod_cast hn
    rw [Nat.cast_one,mul_one]
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos,show (0:ℝ) < 2*Real.pi/n by positivity]
    · rw [div_lt_iff₀ (by linarith : (0:ℝ) < n)]
      nlinarith [Real.pi_pos]
  have h₁ : (root n).re < 1 := by
    have h : (root n).re^2+(root n).im^2 = 1 := by rw [← step_eq]; exact unit_length _
    nlinarith [sq_pos_of_pos hp]
  intro x hx
  have he : root n*conj (root n) = 1 := by rw [← step_eq]; exact unit_star _
  rw [oriented he]
  exact mul_pos (determinants (by positivity) (by linarith) x hx) hp

end RegularDissection.Seven
