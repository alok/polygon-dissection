import RegularDissection.HexMoves
import RegularDissection.HexCells

noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Hex
open MirrorRows
open OddFour (polygon vertex vertex_root)

theorem oblique {u v : Plane} (hd : 0 < planeDet u v)
    (hr : spin (1 : Fin 6) u = u+v) (ht : spin (1 : Fin 6) v = -u)
    (hs : reflectLinear u = v) : Nonempty (Lattice (Grid.oblique hd)) := by
  let G := Grid.oblique hd
  refine ⟨⟨(spin (1 : Fin 6)).toIsometryEquiv,reflectIsometry,
    fun a b => IsometryEquiv.constVAdd ((a:ℝ) • u + ((a:ℝ)+b) • v),?_,?_,?_⟩⟩
  · intro z
    have he : spin (1 : Fin 6) z = (G.p z - G.q z) • u + G.p z • v := by
      calc
        _ = spin (1 : Fin 6) (G.p z • u + G.q z • v) :=
          congrArg _ (Grid.represent hd z).symm
        _ = _ := by rw [map_add,map_smul,map_smul,hr,ht]; module
    change coords G (spin (1 : Fin 6) z) = twist (coords G z)
    have hc := Grid.components hd (G.p z-G.q z) (G.p z)
    rw [he]
    ext <;> simp only [coords,twist,G,hc.1,hc.2] <;> ring
  · intro z
    have he := Grid.oblique_swap hd (0 : Fin 1) (by rw [spin_zero]; exact hs) z
    rw [spin_zero] at he
    ext <;> simp only [coords,mirror,he.1,he.2] <;> ring
  intro a b z
  have he : (a:ℝ) • u + ((a:ℝ)+b) • v + z =
      (G.p z+a) • u + (G.q z+a+b) • v := by
    calc
      _ = (a:ℝ) • u + ((a:ℝ)+b) • v + (G.p z • u + G.q z • v) :=
        congrArg (_ + ·) (Grid.represent hd z).symm
      _ = _ := by module
  have hc := Grid.components hd (G.p z+a) (G.q z+a+b)
  change coords G ((a:ℝ) • u + ((a:ℝ)+b) • v + z) = _
  rw [he]
  ext <;> simp only [coords,offset,G,hc.1,hc.2] <;> ring

theorem hex_turn : spin (1 : Fin 6) east = east+north ∧ spin (1 : Fin 6) north = -east := by
  have h (k : Fin 6) : vertex 6 k = spin k (complexToPlane 1) := by
    rw [vertex_root,spin_complex,mul_one]
  have ht (k : Fin 6) : spin (1 : Fin 6) (vertex 6 k) = vertex 6 (1+k) := by
    rw [h,h,spin_add]
  obtain ⟨h₀,h₁,h₂,_,_,h₅⟩ := hex_vertices
  constructor
  · rw [← h₀,← h₅,ht]; rfl
  rw [← h₂,← h₁,ht]; rfl

theorem coordinates (n : ℕ) (hn : 0 < n) :
    ∃ G : Grid, Nonempty (Lattice G) ∧
      tiles G (host n) =ᶠ[residual Plane] mark (polygon 6) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let u := (n:ℝ)⁻¹ • east
  let v := (n:ℝ)⁻¹ • north
  have hd : 0 < planeDet u v := by
    have he : planeDet u v = ((n:ℝ)⁻¹)^2 * (Real.sqrt 3/2) := by
      simp [u,v,east,north,planeDet]
      ring
    rw [he]
    positivity
  refine ⟨Grid.oblique hd,oblique hd ?_ ?_ ?_,?_⟩
  · simp only [u,v,map_smul,hex_turn.1,smul_add]
  · simp only [u,v,map_smul,hex_turn.2,smul_neg]
  · have ht : reflectLinear east = north := by
      change reflectIsometry _ = _
      apply Plane.ext <;> simp [east,north]
      ring
    simp only [u,v,map_smul,ht]
  rw [hex_set]
  have he := scaled hp hd
  simp only [u,v,smul_inv_smul₀ hp.ne'] at he
  rw [he]
  exact host_total _ n

end RegularDissection.Hex
