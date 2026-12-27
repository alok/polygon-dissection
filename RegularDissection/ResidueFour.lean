import RegularDissection.ResidueLabels

/-! With three classes, a star centred at the target works as soon as the
three incoming directions do not all have the same class. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Residues
open Unified

theorem select_three (d i j k : Fin 3) (hd : d ≠ 0) (h : i ≠ j ∨ j ≠ k) :
    ∃ e f g : Bool, label d i e ≠ label d j f ∧ label d j f ≠ label d k g ∧
      label d i e ≠ label d k g := by
  revert d i j k
  decide

theorem four_labels (d i j k : Fin 3) (hd : d ≠ 0) (h : i ≠ j ∨ j ≠ k) :
    ∃ s : Fin 3 → Bool,
      Function.Bijective (fun l : Fin 3 => ((),label d (![i,j,k] l) (s l))) := by
  obtain ⟨e,f,g,h₁,h₂,h₃⟩ := select_three d i j k hd h
  refine ⟨![e,f,g],?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp⟩
  intro u v huv
  have hh := congrArg Prod.snd huv
  fin_cases u <;> fin_cases v <;> first
    | rfl
    | exact (h₁ hh).elim
    | exact (h₂ hh).elim
    | exact (h₃ hh).elim
    | exact (h₁ hh.symm).elim
    | exact (h₂ hh.symm).elim
    | exact (h₃ hh.symm).elim

variable {a : ℕ} [NeZero a] {A : Plane} {i j k d : Fin 3} {p : Weight}

theorem four (hd : direction a A d (reflectLinear A)) (hn : d ≠ 0)
    {x y z t : Plane}
    (h₀ : direction a A i (t-x)) (h₁ : direction a A j (t-y))
    (h₂ : direction a A k (t-z)) (hc : i ≠ j ∨ j ≠ k) (hp : HasRule p) :
    OrbitTiling (a*3) (motions a (@around (a*3)) (fun _ : Unit => A))
      (shift x p + shift y p + shift z p + shift t p) := by
  obtain ⟨s,hs⟩ := four_labels d i j k hn hc
  have hv : ∀ l : Fin 3, direction a A (![i,j,k] l) (t - ![x,y,z] l) := by
    intro l
    fin_cases l <;> first | exact h₀ | exact h₁ | exact h₂
  have hh := dihedral_labels hd ![x,y,z] (fun _ : Unit => t) (fun _ => ()) ![i,j,k] s hv hs hp
  simpa [pattern,Fin.sum_univ_succ,add_assoc] using hh

end RegularDissection.Residues
