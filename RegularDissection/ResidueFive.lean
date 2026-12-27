import RegularDissection.ResidueLabels

/-! An alternating path of four steps gives a five-position pattern.
One middle source sends its two arrows to distinct targets. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Residues
open Unified

def sink (i : Fin 3 × Bool) : Bool := if i.1 = 0 then false else if i.1 = 1 then i.2 else true
def colour (c d : Fin 3) (i : Fin 3 × Bool) : Fin 3 :=
  if i.1 = 0 then c else if i.1 = 1 then (if i.2 then c else c+d) else c+d

theorem five_labels (c d : Fin 3) (hd : d ≠ 0) :
    Function.Bijective (fun i => (sink i,label d (colour c d i) i.2)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp⟩
  fin_cases d <;> fin_cases c <;> first | contradiction | unfold Function.Injective; decide

variable {a : ℕ} [NeZero a] {A : Plane} {c d : Fin 3} {p : Weight}

theorem five (hd : direction a A d (reflectLinear A)) (hn : d ≠ 0)
    {w x y z t : Plane}
    (h₀ : direction a A c (x-w)) (h₁ : direction a A (c+d) (x-y))
    (h₂ : direction a A c (z-y)) (h₃ : direction a A (c+d) (z-t))
    (hp : HasRule p) :
    OrbitTiling (a*3) (motions a (cyclic (a*3)) (fun _ : Unit => A))
      (shift w p + shift x p + shift y p + shift z p + shift t p) := by
  let X : Fin 3 → Plane := ![w,y,t]
  let Y : Bool → Plane := fun k => if k then z else x
  have hc : ∀ i, direction a A (colour c d i) (Y (sink i) - X i.1) := by
    rintro ⟨i,e⟩
    fin_cases i <;> cases e <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃
  have hh := cyclic_labels hd X Y sink (colour c d) hc (five_labels c d hn) hp
  have he : pattern X p + pattern Y p =
      shift w p + shift x p + shift y p + shift z p + shift t p := by
    simp [pattern,X,Y,Fin.sum_univ_succ]
    ac_rfl
  rwa [he] at hh

end RegularDissection.Residues
