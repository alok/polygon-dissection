import RegularDissection.Moves

/-! A single available translation parallel to a vertex supplies the rest. -/
noncomputable section
open Set Pentagon
open OddFour (vertex vertex_root)
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b)

theorem commutator (i : Fin a) : D.Movable (D.v - spin (high b i) D.v) := by
  let A := (spin (high b i)).toIsometryEquiv
  let B := (spin (high b (-i))).toIsometryEquiv
  let k := (1 : Fin (a*b))
  have he : (((B.trans D.G.symm).trans A).trans D.G) =
      move (spin k (D.v - spin (high b i) D.v)) := by
    ext p : 1
    change D.G (spin (high b i) (D.G.symm (spin (high b (-i)) p))) = _
    have h : spin (high b i) (spin (-k) (spin (-high b i) p)) = spin (-k) p := by
      rw [← spin_add,add_comm,spin_add,spin_spin_neg]
    rw [G_apply,back_apply,map_sub,high_neg,h,sub_add_eq_add_sub,add_sub_assoc,map_add,
      spin_spin_neg,move_apply]
  have hm := ((Runs.high_rotation (D := D) (-i)).trans Runs.back).trans (Runs.high_rotation i)
  have ht : D.Movable (spin k (D.v-spin (high b i) D.v)) := ⟨_,he ▸ hm.trans Runs.go⟩
  simpa only [spin_neg_spin] using ht.rotate (-k)

def VertexPeriod (N : ℕ) := D.Movable (N • vertex (a*b) 0)

theorem VertexPeriod.all {N : ℕ} {D : Steps a b} (h : D.VertexPeriod N) (i : Fin (a*b)) :
    D.Movable (N • vertex (a*b) i) := by
  have e : spin i (vertex (a*b) 0) = vertex (a*b) i := by
    rw [vertex_root,vertex_root,spin_complex,Fin.val_zero,pow_zero,mul_one]
  unfold VertexPeriod at h
  simpa only [map_nsmul,e] using h.rotate i

end RegularDissection.Blocks.Steps
