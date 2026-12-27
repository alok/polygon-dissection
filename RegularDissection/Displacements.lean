import RegularDissection.Trace
import RegularDissection.Circle

/-! The concrete displacement graph of a regular polygon. -/
noncomputable section

open Pentagon SimpleGraph OddFour.Copies
open RegularDissection.Matching
namespace RegularDissection.Blocks
variable {a b : ℕ} [NeZero a] [NeZero b]

def reverse (n : ℕ) [NeZero n] (v : Plane) : Plane :=
  -spin (-(1 : Fin n)) (reflectLinear v)

def vector (a b : ℕ) [NeZero a] [NeZero b] (v : Plane) (i : Fin a × Bool) :=
  spin (high b i.1) (if i.2 then reverse (a*b) v else v)

theorem vector_norm (v : Plane) (i : Fin a × Bool) :
    ‖vector a b v i‖ = ‖v‖ := by
  unfold vector
  rw [LinearIsometryEquiv.norm_map]
  split <;> simp [reverse]

structure Steps (a b : ℕ) [NeZero a] [NeZero b] where
  rows : 2 ≤ a
  layers : 3 ≤ b
  odd : Odd b
  v : Plane
  distinct : Function.Injective (vector a b v)

namespace Steps
variable (D : Steps a b)

def model : Layers Plane (Fin a × Bool) b where
  large := D.layers
  moves j := ⟨fun i => spin (-low a j) (vector a b D.v i),
    (spin (-low a j)).injective.comp D.distinct⟩

theorem length (j : Fin b) (i : Fin a × Bool) : ‖D.model.moves j i‖ = ‖D.v‖ := by
  change ‖spin (-low a j) (vector a b D.v i)‖ = _
  rw [LinearIsometryEquiv.norm_map,vector_norm]

theorem directions : D.model.TwoDirections := by
  let i : Fin a := ⟨1,D.rows⟩
  have hi : i ≠ 0 := by intro e; exact Nat.one_ne_zero (congrArg Fin.val e)
  refine ⟨(i,false),(0,true),(0,false),sphere_independent ?_ ?_ ?_ ?_ ?_⟩
  · exact (D.model.moves 0).injective.ne (by simp [hi])
  · exact (D.model.moves 0).injective.ne (by simp)
  · exact (D.model.moves 0).injective.ne (by simp)
  · rw [D.length,D.length]
  · rw [D.length,D.length]

theorem local_matching :
    ∃ R, ∀ (E : SimpleGraph (Plane × Fin b)) (x : Plane × Fin b),
      E ≤ D.model.graph → (∀ y ∈ disk D.model.graph x R, Odd (E.neighborSet y).ncard) →
      ∃ F : SimpleGraph (Plane × Fin b), Lowers D.model.graph E F x R := by
  have hq : 3 ≤ Fintype.card (Fin a × Bool) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    have := D.rows
    omega
  obtain ⟨k,_,hk,⟨m,rfl⟩,ht⟩ := odd_lift (a := a) D.odd
  have adj (t : ℕ) (p : Plane × Fin b) :
      D.model.graph.Adj (walk k D.v t p) (walk k D.v (t+1) p) := by
    obtain ⟨i,hi⟩ := walk_step hk D.v t p
    exact Or.inl ⟨(i,false),hi.symm⟩
  let _ : IsAddTorsionFree Plane := ⟨by
    intro n hn x y _ h
    rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ] at h
    exact smul_right_injective Plane (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0) h⟩
  apply D.model.lowering (m := m) hq D.directions (walk k D.v) (fun i _ => adj i)
  intro p
  rw [← walk_closed D.layers hk D.v ht]
  exact (adj _ p).symm

end Steps
end RegularDissection.Blocks
