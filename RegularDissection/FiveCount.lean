import RegularDissection.GlideCopies
import RegularDissection.FiveBorder

noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Glide.Five
variable {r : Circle} {s : ℕ}

def weight (r : ℂ) (u : ℝ) :=
  mark (face (C r u) (B r u) (A r u)) + mark (face (C r u) (A r u) 1) +
    mark (face (C r u) 1 (D r u))

def Good (r : ℂ) (u : ℝ) :=
  0 < side (C r u) (B r u) (A r u) ∧ 0 < side (C r u) (A r u) 1 ∧
    0 < side (C r u) 1 (D r u)

theorem oriented (hx : 1/4 < (r:ℂ).re) (hx' : (r:ℂ).re < 1/2)
    (hy : 0 < (r:ℂ).im) (hs : 1 ≤ s) (hs' : s ≤ 4) :
    Good r (amount s) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := factors hs hs' hx
  have h₀ : 0 < 1-2*(r:ℂ).re := by linarith
  rw [Good,first,second (unit_length r),third (unit_length r)]
  exact ⟨by positivity,by positivity,by positivity⟩

theorem crossing_copy (h : Good r (amount s)) (j k i : ℕ) :
    ∀ᶠ p in residual Plane, -copy r (route r (amount s)) s j k i p =
      2 * (weight r (amount s) ((place r s j k i).symm p):ℤ) := by
  let F := action r s j k i
  let g := (place r s j k i).symm
  have hg (p : Plane) : F (complexToPlane.symm (g p)) = complexToPlane.symm p := by
    apply complexToPlane.injective
    rw [show F = action r s j k i from rfl,← place_apply,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
    exact (place r s j k i).apply_symm_apply p
  have hf := action_side r s j k i
  have hi : (-1:ℝ)^i ≠ 0 := by positivity
  filter_upwards [image_count h.1 hf hg hi,image_count h.2.1 hf hg hi,
    image_count h.2.2 hf hg hi] with p hp hq ht
  let E := pull F (crossing (complexToPlane.symm p))
  have he (x y : ℂ) : E x y = -E y x := crossing_reverse _ _ _
  have hl (a w : ℂ) : Along E a w := by
    have hm (z : ℂ) (hz : OnLine a w z) :
        OnLine (F a) (F (a+w) - F a) (F z) := by
      obtain ⟨t,rfl⟩ := hz
      refine ⟨t,?_⟩
      have hf : OddFour.Flat F := by
        have e : F = PlaneRule.act (place r s j k i) := by
          funext x
          apply complexToPlane.injective
          rw [PlaneRule.act_apply,place_apply]
        rw [e]
        exact PlaneRule.flat _
      obtain ⟨⟨b,c,d,hr⟩,⟨e,f,l,hi⟩⟩ := hf
      apply Complex.ext <;>
        simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
          Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,hr,hi] <;> ring
    intro x y z h₁ h₂ h₃
    exact crossing_along _ _ _ _ _ _ (hm _ h₁) (hm _ h₂) (hm _ h₃)
  have hsg : (-1:ℤ)^i * sign ((-1:ℝ)^i) = 1 := by
    rcases Nat.even_or_odd i with hh|hh
    · rw [hh.neg_one_pow,hh.neg_one_pow]; norm_num [sign]
    · rw [hh.neg_one_pow,hh.neg_one_pow]; norm_num [sign]
  change -((-1:ℤ)^i * border _ _ _ _ E) = _
  rw [← mul_neg,three (unit_star r) _ he hl]
  unfold E F
  rw [hp,hq,ht,weight,Pi.add_apply,Pi.add_apply,Nat.cast_add,Nat.cast_add]
  unfold g
  linear_combination
    2 * ( (mark (face (C r (amount s)) (B r (amount s)) (A r (amount s)))
        ((place r s j k i).symm p):ℤ) +
      (mark (face (C r (amount s)) (A r (amount s)) 1) ((place r s j k i).symm p):ℤ) +
      (mark (face (C r (amount s)) 1 (D r (amount s))) ((place r s j k i).symm p):ℤ)) * hsg

end RegularDissection.Glide.Five
