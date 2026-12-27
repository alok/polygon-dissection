import RegularDissection.Entry

/-! The two ends in adjacent charts are images of one common planar piece. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Blocks.Steps
open Wedge
variable {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b)

def Placed (a : ℕ) [NeZero a] (j : Fin b) (P E : Set Plane) :=
  ∃ i : Index a, E = branch b i '' (turn a j '' P)

def Link (j k : Fin b) (g : Motion) : Prop :=
  ∀ P : Set Plane, ∃ h : Motion,
    (Placed a j P (h '' P) ∧ Placed a k (g '' P) (D.G '' (h '' P))) ∨
    (Placed a j P (D.G '' (h '' P)) ∧ Placed a k (g '' P) (h '' P))

variable {D} {j k : Fin b} {g : Motion}

theorem Link.symm (hl : D.Link j k g) : D.Link k j g.symm := by
  intro P
  obtain ⟨h,he⟩ := hl (g.symm '' P)
  have eq : g '' (g.symm '' P) = P := by simp [image_image]
  rw [eq] at he
  refine ⟨g.symm.trans h,?_⟩
  have he' : (g.symm.trans h) '' P = h '' (g.symm '' P) := by rw [image_image]; rfl
  rw [he']
  exact he.elim (fun t => .inr t.symm) (fun t => .inl t.symm)

variable (D)

theorem link_forward (j : Fin b) (i : Index a) :
    D.Link j (j+1) (move (D.model.moves j i)) := by
  let m := move (D.model.moves j i)
  let q := nextIndex a j i
  let g := (turn a j).trans (branch b i)
  let h := (m.trans (turn a (j+1))).trans (branch b q)
  have eqg (P : Set Plane) : Placed a j P (g '' P) :=
    ⟨i,by rw [image_image]; rfl⟩
  have eqh (P : Set Plane) : Placed a (j+1) (m '' P) (h '' P) :=
    ⟨q,by rw [image_image,image_image]; rfl⟩
  have eq (x : Plane) : D.slot (true,q) (turn a (j+1) (m x)) =
      D.slot (false,i) (turn a j x) := by
    have e := DFunLike.congr_fun (D.same_source (0,j) i) x
    simp only [source_apply,base_apply,zero_add,add_zero,Matching.Layers.forward] at e
    exact e
  intro P
  by_cases he : i.2 = false
  · refine ⟨g,.inl ⟨eqg P,?_⟩⟩
    have e (x : Plane) : D.G (g x) = h x := by
      have hq : q.2 = false := he
      have h' := eq x
      simp only [slot,hq,he,Bool.true_eq_false,↓reduceIte,
        IsometryEquiv.trans_apply] at h'
      exact (D.G.symm_apply_eq.mp h').symm
    rw [image_image,show (fun x => D.G (g x)) = h from funext e]
    exact eqh P
  have he' : i.2 = true := Bool.eq_true_of_not_eq_false he
  refine ⟨h,.inr ⟨?_,eqh P⟩⟩
  have e (x : Plane) : D.G (h x) = g x := by
    have hq : q.2 = true := he'
    have h' := eq x
    simp only [slot,hq,he',Bool.false_eq_true,↓reduceIte,IsometryEquiv.trans_apply] at h'
    exact (D.G.symm_apply_eq.mp h'.symm).symm
  rw [image_image,show (fun x => D.G (h x)) = g from funext e]
  exact eqg P

end RegularDissection.Blocks.Steps
