import RegularDissection.Basic

/-! The outer polygon has centre zero and first two vertices 1,r.
The glide translates parallel to the edge. -/
noncomputable section
open scoped ComplexConjugate
open Function
namespace RegularDissection.Glide

def mirror (z : ℂ) := 1 - conj z
def turn (r z : ℂ) := r*z
def step (r : ℂ) (u : ℝ) (z : ℂ) := r*mirror z + u*(1-r)
def amount (s : ℕ) : ℝ := (s:ℝ) / (2*s+1)

variable {r : ℂ} (hr : r * conj r = 1) (u : ℝ)
include hr

theorem shift (z : ℂ) (c : ℝ) :
    step r u (z+c*(1-r)) = step r u z + c*(1-r) := by
  simp only [step,mirror,map_add,map_mul,map_sub,map_one,Complex.conj_ofReal]
  linear_combination (c:ℂ) * hr

theorem twice (z : ℂ) :
    step r u (step r u z) = z + ((2*u-1:ℝ):ℂ)*(1-r) := by
  simp only [step,mirror,map_add,map_mul,map_sub,map_one,Complex.conj_ofReal,
    starRingEnd_self_apply,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_one]
  linear_combination ((u:ℂ) - 1 + z) * hr

theorem pair_steps (j : ℕ) (z : ℂ) :
    (step r u)^[2*j] z = z + (((j:ℝ)*(2*u-1):ℝ):ℂ)*(1-r) := by
  induction j with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,iterate_succ_apply',iterate_one,ih,twice hr u]
    push_cast
    ring

theorem last_step (s : ℕ) :
    (step r (amount s))^[2*s+1] = turn r ∘ mirror := by
  funext z
  rw [iterate_succ_apply,pair_steps hr]
  have h : (s:ℝ)*(2*amount s-1) = -amount s := by
    unfold amount
    field_simp
    ring
  rw [h,Complex.ofReal_neg]
  simp only [step,comp_apply,turn]
  ring

end RegularDissection.Glide
