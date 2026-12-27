import RegularDissection.HexVertices
import RegularDissection.HexGrid
import RegularDissection.SidesDivideTwice

noncomputable section
open Set Pentagon Filter
open OddFour (polygon vertex polygon_interior_nonempty polygon_closure_interior)
namespace RegularDissection
open MirrorRows

theorem hex_even (m : ℕ) (hm : 0 < m) : CanDissect 6 (2*m) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  let u := (m:ℝ)⁻¹ • MirrorRows.east
  let v := (m:ℝ)⁻¹ • MirrorRows.north
  have hd : 0 < planeDet u v := by
    have he : planeDet u v = ((m:ℝ)⁻¹)^2 * (Real.sqrt 3/2) := by
      simp [u,v,MirrorRows.east,MirrorRows.north,planeDet]
      ring
    rw [he]
    positivity
  let G := Grid.oblique hd
  have hu : reflectLinear u = v := by
    have ht : reflectLinear MirrorRows.east = MirrorRows.north := by
      change reflectIsometry _ = _
      apply Plane.ext <;> simp [MirrorRows.east,MirrorRows.north]
      ring
    simp only [u,v,map_smul,ht]
  have hs : ∀ x, G.p (reflectIsometry x) = G.q x ∧ G.q (reflectIsometry x) = G.p x := by
    intro x
    simpa only [spin_zero] using Grid.oblique_swap hd (0 : Fin 1) (by rw [spin_zero]; exact hu) x
  have he : polygon 6 = G.region (zone (-(m:ℝ)) m m) := by
    rw [hex_set]
    simpa only [u,v,smul_inv_smul₀ hp.ne'] using scaled hp hd
  have ht : IsCompact (polygon 6) := (finite_range (vertex 6)).isCompact_convexHull ℝ
  obtain ⟨_,h⟩ := tile G (neg_nonpos.mpr hp.le) le_rfl hm hs ht
    (polygon_closure_interior (by decide)) (polygon_interior_nonempty (by decide)) he
  exact h.canDissect (by simp)

theorem hexagon {k : ℕ} (hk : 2 ≤ k) (h : 2 ∣ k ∨ 3 ∣ k) : CanDissect 6 k := by
  rcases h with ⟨m,rfl⟩|⟨m,rfl⟩
  · exact hex_even m (by omega)
  exact sides_divide_twice 6 _ (by decide) hk ⟨m,by omega⟩

end RegularDissection
