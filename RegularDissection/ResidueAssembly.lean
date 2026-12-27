import RegularDissection.ResidueBranches

/-! Group contributions by their target and rotation class. This is a
pointwise identity of multiplicities before any boundary is discarded. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Residues
open Unified Blocks
variable {ι σ τ κ : Type*} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype κ]
  {a b : ℕ} [NeZero a] [NeZero b]

theorem gather (E : σ ≃ κ × Fin b) (r : σ → Fin (a*b)) (q : κ → Weight)
    (hr : ∀ t, layer a b (r t) = (E t).2) :
    ∑ t, dihedralSum a (turn (r t) (q (E t).1)) = dihedralSum (a*b) (∑ k, q k) := by
  rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type, dihedralSum_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [E.apply_symm_apply]
  rw [← dihedralSum_sum]
  apply dihedral_layers
  intro i j h
  simpa only [Function.comp_apply,hr,E.apply_symm_apply] using h

theorem assemble (f : ι → Unified.Motion) (A : τ → Plane)
    (p : σ → Weight) (side : σ → Bool) (r : σ → Fin (a*b))
    (u : Weight) (q : κ → Weight) (E : σ × τ ≃ κ × Fin b)
    (hp : ∀ i, HasRule (p i))
    (hu : ∑ i, total f (branch (side i) (r i) (p i)) = dihedralSum (a*b) u)
    (hr : ∀ i j, layer a b (r i) = (E (i,j)).2)
    (hq : ∀ i j, shift (step (A j) (side i) (r i)) (p i) = q (E (i,j)).1) :
    OrbitTiling (a*b) (motions a f A) (u + ∑ k, q k) := by
  refine ⟨∑ i, branch (side i) (r i) (p i),
    HasRule.sum fun i => branch_rule (hp i) _ _, EventuallyEq.of_eq ?_⟩
  rw [total_sum]
  simp_rw [motions_total,translated,hq]
  rw [Finset.sum_add_distrib,hu,dihedralSum_add]
  congr 1
  have hg := gather E (fun t => r t.1) q (fun t => hr t.1 t.2)
  rwa [Fintype.sum_prod_type] at hg

end RegularDissection.Residues
