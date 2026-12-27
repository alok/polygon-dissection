import RegularDissection.Depth
import Mathlib.Tactic.Module

/-! Rotating any interior ball and averaging gives one about the centre. -/
noncomputable section
open Set Pentagon
open OddFour (polygon root vertex polygon_interior_nonempty)
namespace RegularDissection
variable {n : ℕ} {s l d ρ : ℝ}

theorem central_ball (hn : 3 ≤ n) : ∃ ρ : ℝ, 0 < ρ ∧ deep n 1 ρ 0 := by
  obtain ⟨x,hx⟩ := polygon_interior_nonempty hn
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hb : deep n 1 (r/2) x := by
    intro u hu
    have h : x + u ∈ Metric.ball x r := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
      linarith
    simpa only [enlarged,mem_ofPred_eq,inv_one,one_smul] using hsub h
  have hn' : 0 < n := by omega
  have hz : ∑ i : Fin n, spin i x = 0 := by
    obtain ⟨z,rfl⟩ := complexToPlane.surjective x
    have h : IsPrimitiveRoot (root n) n := Complex.isPrimitiveRoot_exp n hn'.ne'
    have hs : ∑ i : Fin n, root n ^ i.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => root n ^ j)]
      exact h.geom_sum_eq_zero (by omega)
    simp_rw [spin_complex,← map_sum,← Finset.sum_mul,hs,zero_mul,map_zero]
  have h := (deep_convex n 1 (r/2)).centerMass_mem (t := Finset.univ)
    (w := fun _ : Fin n => (1 : ℝ)) (z := fun i => spin i x)
    (by simp) (by simpa using hn') (fun i _ => hb.spin i)
  refine ⟨r/2,by positivity,?_⟩
  simpa [Finset.centerMass,hz] using h

theorem buffer (h : deep n 1 ρ 0) (hl : 0 < l) (hs : l < s) (hd : d ≤ l*ρ)
    (x : Plane) (hx : x ∈ enlarged n (s-l)) : deep n s d x := by
  have hs' : 0 < s := hl.trans hs
  have ht : 0 < s-l := sub_pos.mpr hs
  intro u hu
  have hv : l⁻¹ • u ∈ polygon n := by
    have hb : ‖l⁻¹ • u‖ ≤ ρ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl),inv_mul_le_iff₀ hl]
      exact hu.trans hd
    simpa only [enlarged,mem_ofPred_eq,inv_one,one_smul,zero_add] using h _ hb
  change (s-l)⁻¹ • x ∈ polygon n at hx
  have hc : Convex ℝ (polygon n) := convex_convexHull ℝ (range (vertex n))
  have he := hc hx hv (show 0 ≤ (s-l)/s by positivity) (show 0 ≤ l/s by positivity)
    (by field_simp; ring)
  change s⁻¹ • (x+u) ∈ polygon n
  rw [smul_smul,smul_smul,show (s-l)/s * (s-l)⁻¹ = s⁻¹ by field_simp,
    show l/s * l⁻¹ = s⁻¹ by field_simp,← smul_add] at he
  exact he

end RegularDissection
