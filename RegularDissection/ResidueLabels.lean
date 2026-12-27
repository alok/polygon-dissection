import RegularDissection.ResidueDirections

/-! A single shift. Only the rotation classes of the arrows are needed
for the finite bijection, not the rotation indices themselves. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Residues
open Blocks Unified
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {a b : ℕ} [NeZero a] [NeZero b] {A : Plane} {d : Fin b} {p : Weight}

def label (d c : Fin b) (e : Bool) := if e then c-d else c

omit [Fintype ι] [Fintype κ] in
theorem fills_unit {r : ι → Fin (a*b)} {f : ι → Fin b} {T : ι → κ}
    (h : Function.Bijective (fun i => (T i,f i)))
    (hr : ∀ i, layer a b (r i) = f i) :
    fills a b r (fun t : ι × Unit => T t.1) := by
  unfold fills
  simp_rw [hr]
  refine h.comp (show Function.Bijective (Prod.fst : ι × Unit → ι) from ?_)
  exact ⟨fun ⟨x,_⟩ ⟨y,_⟩ he => Prod.ext he (Subsingleton.elim _ _),fun x => ⟨(x,()),rfl⟩⟩

theorem cyclic_labels (hd : direction a A d (reflectLinear A))
    (x : ι → Plane) (y : κ → Plane) (T : ι × Bool → κ) (c : ι × Bool → Fin b)
    (hc : ∀ i, direction a A (c i) (y (T i) - x i.1))
    (hf : Function.Bijective (fun i => (T i,label d (c i) i.2))) (hp : HasRule p) :
    OrbitTiling (a*b) (motions a (cyclic (a*b)) (fun _ : Unit => A)) (pattern x p + pattern y p) := by
  choose r hr he using fun i => (hc i).offer hd i.2
  refine cyclic_pattern _ x y r (fun t => T t.1) hp (fills_unit hf hr) ?_
  intro i _
  rw [he]; abel

theorem dihedral_labels (hd : direction a A d (reflectLinear A))
    (x : ι → Plane) (y : κ → Plane) (T : ι → κ) (c : ι → Fin b) (s : ι → Bool)
    (hc : ∀ i, direction a A (c i) (y (T i) - x i))
    (hf : Function.Bijective (fun i => (T i,label d (c i) (s i)))) (hp : HasRule p) :
    OrbitTiling (a*b) (motions a (@around (a*b)) (fun _ : Unit => A)) (pattern x p + pattern y p) := by
  choose r hr he using fun i => (hc i).offer hd (s i)
  refine dihedral_pattern _ x y s r (fun t => T t.1) hp (fills_unit hf hr) ?_
  intro i _
  rw [he]; abel

end RegularDissection.Residues
