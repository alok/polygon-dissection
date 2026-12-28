import RegularDissection.SevenPositive
import RegularDissection.SevenMotion

/-! Integer coordinates in the basis r⁻¹,1,r,r² for r = exp(πi/6).
Multiplying the drawing of twelve-nine/README.md by 1 + r⁻¹ sends
6 + i(12-6√3) to 12. Its three placements become z, r conj z,
r z + 4(1+r). Each is repeated at angles 0, 120 and 240 degrees. -/
noncomputable section
open Pentagon
open OddFour (root)
open scoped ComplexConjugate
namespace RegularDissection.Euler396.Twelve
open Seven Glide

def r : Circle := Seven.step 12

theorem root_eq : (r:ℂ) = root 12 := step_eq 12

theorem cosine : 2*(r:ℂ).re = Real.sqrt 3 := by
  rw [root_eq,← pow_one (root 12),OddFour.root_re,Nat.cast_one,mul_one,Nat.cast_ofNat,
    show 2*Real.pi/12 = Real.pi/6 by ring,Real.cos_pi_div_six]
  ring

theorem cube : (r:ℂ)^3 = r - conj (r:ℂ) := by
  have h : ((r:ℂ) + conj (r:ℂ))^2 = 3 := by
    have ha : ((2*(r:ℂ).re:ℝ):ℂ) = (r:ℂ) + conj (r:ℂ) := by rw [Complex.add_conj]
    rw [← ha,cosine,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hu : (r:ℂ) * conj (r:ℂ) = 1 := unit_star r
  linear_combination (r:ℂ)*h - (2*(r:ℂ)+conj (r:ℂ))*hu

def turn1 (x : Seed) : Seed := ⟨0,x.a-x.e,x.b,x.c+x.e,x.d⟩
def reverse (x : Seed) : Seed := ⟨x.e,x.d,x.c,x.b,x.a⟩
def offset : Seed := ⟨0,0,4,4,0⟩
def zero : Seed := ⟨0,0,0,0,0⟩
def translated (x : Seed) : Seed := ⟨x.a,x.b,x.c+4,x.d+4,x.e⟩

def turns : ℕ → Seed → Seed
  | 0, x => x
  | i+1, x => turn1 (turns i x)

def vertex (i : ℕ) := turns i ⟨0,0,12,0,0⟩

theorem one_step (x : Seed) : pt r (turn1 x) = r * pt r x := by
  have hu : (r:ℂ)*conj (r:ℂ) = 1 := unit_star r
  simp only [pt,turn1,Int.cast_zero,Int.cast_sub,Int.cast_add]
  linear_combination -(x.e:ℂ)*cube - ((x.a:ℂ)*conj (r:ℂ)+x.b)*hu

theorem flip_eq (x : Seed) : pt r (reverse x) = conj (pt r x) := by
  simp [pt,reverse]
  ring

theorem translate_eq (x : Seed) : pt r (translated x) = pt r x + pt r offset := by
  simp [translated,pt,offset]
  ring

theorem turns_eq (i : ℕ) (x : Seed) : pt r (turns i x) = (r:ℂ)^i * pt r x := by
  induction i with
  | zero => simp [turns]
  | succ i ih => rw [turns,one_step,ih,pow_succ',mul_assoc]

theorem vertex_eq (i : ℕ) : pt r (vertex i) = (r:ℂ)^i * ((12:ℕ):ℂ) := by
  rw [vertex,turns_eq]
  simp [pt]

end RegularDissection.Euler396.Twelve
