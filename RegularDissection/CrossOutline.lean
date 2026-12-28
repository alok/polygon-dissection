import RegularDissection.CrossFan

noncomputable section
open Pentagon Filter Finset
open OddFour (polygon root)
namespace RegularDissection.Glide
variable {n t : ℕ}

theorem count_sector (hn : 3 ≤ n) (ht : 0 < t) (i : Fin n) :
    ∀ᶠ p in residual Plane, loop (crossing (complexToPlane.symm p))
      0 ((t:ℂ)*root n^i.val) ((t:ℂ)*root n^(i.val+1)) =
      2 * (mark (position i '' Fan.triangle n) ((t:ℝ)⁻¹ • p):ℤ) := by
  let f := fun z : ℂ => (t:ℂ)*z
  have hs : SideMap f ((t:ℝ)^2) := by
    intro a b c
    simpa only [f,Complex.natCast_re,Complex.natCast_im,sq,zero_mul,add_zero] using
      multiplies (t:ℂ) a b c
  have he (p : Plane) : f (complexToPlane.symm ((t:ℝ)⁻¹ • p)) = complexToPlane.symm p := by
    apply complexToPlane.injective
    have h : ∀ z : ℂ, f z = (t:ℝ) • z := by simp [f,Complex.real_smul]
    rw [h,map_smul,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,
      smul_inv_smul₀ (by positivity : (t:ℝ) ≠ 0)]
  have hl : 0 < (t:ℝ)^2 := by positivity
  filter_upwards [image_count (wedge hn i.val) hs (g := fun p => (t:ℝ)⁻¹ • p) he hl.ne'] with p hp
  rw [sector hn]
  simpa only [loop,pull,f,mul_zero,sign,ite_eq_left hl,one_mul] using hp

theorem reverse_outline {E : ℂ → ℂ → ℤ} {r : ℂ} (hn : r^n = 1)
    (he : ∀ u v, E u v = -E v u) (t : ℕ) :
    -outline r n t E = ∑ k ∈ range n,
      loop E 0 ((t:ℂ)*r^k) ((t:ℂ)*r^(k+1)) := by
  have h (k) : loop E 0 ((t:ℂ)*r^k) ((t:ℂ)*r^(k+1)) =
      - E ((turn r)^[k+1] t) ((turn r)^[k] t) +
        (E 0 ((t:ℂ)*r^k) - E 0 ((t:ℂ)*r^(k+1))) := by
    rw [loop,power_turn,power_turn,mul_comm (r^k),mul_comm (r^(k+1)),
      he ((t:ℂ)*r^k) ((t:ℂ)*r^(k+1)),he ((t:ℂ)*r^(k+1)) 0]
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_neg_distrib,sum_range_sub' (fun k => E 0 ((t:ℂ)*r^k)),
    hn,pow_zero,sub_self,add_zero]
  rfl

theorem frame_index (hn : 3 ≤ n) (ht : 0 < t) :
    ∀ᶠ p in residual Plane,
      -outline (root n) n t (crossing (complexToPlane.symm p)) =
      2 * (mark (enlarged n t) p:ℤ) := by
  have hp : IsPrimitiveRoot (root n) n := Complex.isPrimitiveRoot_exp n (by omega)
  have H := (central_triangles hn).tiling.count
  have h := residual_scale (p := fun x =>
    (∑ i : Fin n, mark (position i '' Fan.triangle n)) x = mark (polygon n) x)
    (by positivity : (t:ℝ)⁻¹ ≠ 0) H
  filter_upwards [h,eventually_all.mpr (count_sector hn ht)] with p hc he
  have hm : mark (enlarged n t) p = mark (polygon n) ((t:ℝ)⁻¹ • p) := by
    rw [mark_apply,mark_apply]
    rfl
  rw [reverse_outline hp.pow_eq_one (crossing_reverse _),hm,← hc,Finset.sum_apply,
    Nat.cast_sum,mul_sum,← Fin.sum_univ_eq_sum_range (fun k =>
      loop (crossing (complexToPlane.symm p)) 0 ((t:ℂ)*root n^k) ((t:ℂ)*root n^(k+1)))]
  exact sum_congr rfl fun i _ => he i

end RegularDissection.Glide
