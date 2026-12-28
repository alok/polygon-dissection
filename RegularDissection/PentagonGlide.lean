import RegularDissection.FiveInterior
import RegularDissection.ScaledSupport

/-! A single, connected three-triangle prototype. The same shape works
for every number of concentric layers, up to a common similarity. -/
noncomputable section
open Set Pentagon Filter
open OddFour (root polygon)
namespace RegularDissection.Glide.Five

def generator (n : ℕ) : Circle := Circle.exp (2*Real.pi/n)

theorem generator_spec (n : ℕ) : (generator n:ℂ) = root n := by
  rw [generator,Circle.coe_exp,← pow_one (root n),OddFour.root_pow,Nat.cast_one,mul_one]

theorem range_five : 1/4 < (generator 5:ℂ).re ∧ (generator 5:ℂ).re < 1/2 ∧
    0 < (generator 5:ℂ).im := by
  rw [generator_spec]
  have ht : (root 5).re = (Real.sqrt 5 - 1)/4 := by
    rw [← pow_one (root 5),OddFour.root_re,Nat.cast_one,mul_one,Nat.cast_ofNat,
      show 2*Real.pi/5 = 2*(Real.pi/5) by ring,Real.cos_two_mul,Real.cos_pi_div_five]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have h : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have h₁ : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have h₂ : Real.sqrt 5 < 3 := by nlinarith
  have h₃ := positive_wedge (n := 5) (by decide)
  rw [side_cycle] at h₃
  exact ⟨by linarith,by linarith,by simpa [side,area] using h₃⟩

theorem support (r : ℂ) (u : ℝ) (x : Plane) :
    0 < weight r u x ↔ x ∈ shape r u := by
  simp only [weight,Pi.add_apply,shape,mem_union,mark_apply]
  split <;> split <;> split <;> simp_all

theorem copies {s t : ℕ} (hs : 1 ≤ s) (hs' : s ≤ 4) (ht : 0 < t) :
    ∃ P, IsConnected P ∧ IsConnected (interior P) ∧ Dissects (polygon 5) P
      (fun i => normalized (by positivity : (t:ℝ) ≠ 0) (moves (generator 5) 5 s t i)) := by
  let r := generator 5
  let u := amount s
  have hm : 0 < (t:ℝ) := by exact_mod_cast ht
  have hh : Good r u :=
    oriented range_five.1 range_five.2.1 range_five.2.2 hs hs'
  have hw := count_all (by decide : 3 ≤ 5) (generator_spec 5) ht
    (symmetric r u) (crossing_copy hh)
  have hs₀ := solid hh.1 hh.2.1 hh.2.2
  have he := scaled_support (by decide : 3 ≤ 5) hm hs₀ (support r u) hw
  let f : Plane ≃ₜ Plane := (Homeomorph.smulOfNeZero (t:ℝ) hm.ne').symm
  refine ⟨_,(connected r u).image f f.continuous.continuousOn,?_,he⟩
  rw [← Homeomorph.image_interior]
  exact (interior_shape hh).image f f.continuous.continuousOn

end RegularDissection.Glide.Five

namespace RegularDissection

theorem pentagon_glide {s t : ℕ} (hs : 1 ≤ s) (hs' : s ≤ 4) (ht : 0 < t) :
    CanDissect 5 (5*(2*s+1)*t^2) := by
  obtain ⟨_,_,_,h⟩ := Glide.Five.copies hs hs' ht
  exact h.canDissect (Glide.size 5 s t)

end RegularDissection
