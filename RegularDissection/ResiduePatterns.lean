import RegularDissection.ResidueAssembly

/-! One finite pattern for the two families. A tile of arbitrary shape
can be put at every point of the pattern, with no change of motions. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Residues
open Unified Blocks
variable {ι σ τ κ : Type*} [Fintype ι] [Fintype σ] [Fintype τ] [Fintype κ]
  {a b : ℕ} [NeZero a] [NeZero b] {p : Weight}

def fills (a b : ℕ) [NeZero a] [NeZero b] (r : σ → Fin (a*b)) (T : σ × τ → κ) :=
  Function.Bijective (fun t : σ × τ => (T t,layer a b (r t.1)))

theorem send (f : ι → Unified.Motion) (A : τ → Plane)
    (x : σ → Plane) (y : κ → Plane) (side : σ → Bool) (r : σ → Fin (a*b))
    (u : Weight) (T : σ × τ → κ)
    (hp : HasRule p)
    (hu : ∑ i, total f (branch (side i) (r i) (shift (x i) p)) = dihedralSum (a*b) u)
    (hf : fills a b r T)
    (he : ∀ i j, x i + step (A j) (side i) (r i) = y (T (i,j))) :
    OrbitTiling (a*b) (motions a f A) (u + pattern y p) := by
  apply assemble f A (fun i => shift (x i) p) side r u (fun k => shift (y k) p)
    (Equiv.ofBijective _ hf) (fun i => hp.shift (x i)) hu (fun _ _ => rfl)
  intro i j
  change shift _ (shift (x i) p) = shift (y (T (i,j))) p
  rw [← he]
  funext z
  simp only [shift]
  congr 1
  abel

theorem cyclic_pattern (A : τ → Plane) (x : ι → Plane) (y : κ → Plane)
    (r : ι × Bool → Fin (a*b)) (T : (ι × Bool) × τ → κ)
    (hp : HasRule p) (hf : fills a b r T)
    (he : ∀ i j, x i.1 + step (A j) i.2 (r i) = y (T (i,j))) :
    OrbitTiling (a*b) (motions a (cyclic (a*b)) A) (pattern x p + pattern y p) := by
  refine send (cyclic (a*b)) A (fun i => x i.1) y Prod.snd r _ T hp ?_ hf he
  rw [Fintype.sum_prod_type,pattern,dihedralSum_sum]
  exact Finset.sum_congr rfl fun i _ => cyclic_pair (fun e => r (i,e)) _

theorem dihedral_pattern (A : τ → Plane) (x : ι → Plane) (y : κ → Plane)
    (side : ι → Bool) (r : ι → Fin (a*b)) (T : ι × τ → κ)
    (hp : HasRule p) (hf : fills a b r T)
    (he : ∀ i j, x i + step (A j) (side i) (r i) = y (T (i,j))) :
    OrbitTiling (a*b) (motions a (@around (a*b)) A) (pattern x p + pattern y p) := by
  refine send (@around (a*b)) A x y side r _ T hp ?_ hf he
  rw [pattern,dihedralSum_sum]
  exact Finset.sum_congr rfl fun i _ => dihedral_single _ _ _

end RegularDissection.Residues
