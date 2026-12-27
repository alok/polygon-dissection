import RegularDissection.Radius
import RegularDissection.LayerSize
import RegularDissection.OddWalk

/-! A single modification radius for all the layers and components. -/
open Set SimpleGraph OddFour.Copies

namespace RegularDissection.Matching
variable {V : Type*} {X : SimpleGraph V} {r d : ℕ}

theorem uniform_cut (h : ∀ x U, Crossing X x U → Witness X x d r U)
    (hf : ∀ x t, (disk X x t).Finite) (x : V) (t : ℕ) :
    CutBound X d (disk X x (t+1)) (disk X x (t+(r+2))) := by
  intro U u hu v _ h₁ h₂ ha
  rintro ⟨a,haa,hadj⟩ ⟨b,hbb,hbadj⟩
  obtain ⟨s,hs,_,hc⟩ := h u U ⟨h₁,v,a,b,ha,hadj,hbadj,h₂,haa,hbb⟩
  let N := t+(r+2)
  have sub : s ⊆ exits X U (disk X x N) := by
    intro e he
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hs he
    exact ⟨h₀,h₁,h₂,enlarge (show t+1+r ≤ N by unfold N; omega) (around hu h₃)⟩
  have fin : (exits X U (disk X x N)).Finite :=
    ((hf x (N+1)).prod (hf x N)).subset (fun e he =>
      ⟨step he.2.2.2 he.2.1.symm,he.2.2.2⟩)
  exact hc ▸ ncard_le_ncard sub fin

namespace Layers
variable {A ι : Type*} [AddCommGroup A] {b : ℕ} [NeZero b] (L : Layers A ι b)

def translateLayer (a : A) : Equiv.Perm (A × Fin b) :=
  (Equiv.addLeft a).prodCongr (Equiv.refl _)

theorem move_edges (a : A) (x y : A × Fin b) :
    L.graph.Adj (translateLayer a x) (translateLayer a y) ↔ L.graph.Adj x y := by
  have mv (z : A × Fin b) (i : ι) :
      L.forward (translateLayer a z) i = translateLayer a (L.forward z i) :=
    Prod.ext (add_assoc _ _ _) rfl
  change ((∃ i, L.forward _ i = _) ∨ (∃ i, L.forward _ i = _)) ↔ _
  simp only [mv,Equiv.apply_eq_iff_eq]
  rfl

theorem move_disk (a : A) (x y : A × Fin b) (t : ℕ) (hy : y ∈ disk L.graph x t) :
    translateLayer a y ∈ disk L.graph (translateLayer a x) t := by
  induction t generalizing y with
  | zero =>
    have he : y = x := by simpa using hy
    rw [he]
    exact center_mem
  | succ t ih =>
    rcases back hy with rfl|⟨z,hz,ha⟩
    · exact center_mem
    exact step (ih z hz) ((L.move_edges a _ _).mpr ha)

theorem move_witness (a : A) {x : A × Fin b} (h : ∀ U, Crossing L.graph x U → Witness L.graph x d r U)
    (U : Set (A × Fin b)) (hc : Crossing L.graph (translateLayer a x) U) :
    Witness L.graph (translateLayer a x) d r U := by
  let f := translateLayer (b := b) a
  obtain ⟨hx,y,z,w,hy,hz,hw,hny,huz,hnw⟩ := hc
  obtain ⟨y,rfl⟩ := f.surjective y
  obtain ⟨z,rfl⟩ := f.surjective z
  obtain ⟨w,rfl⟩ := f.surjective w
  have ho : Crossing L.graph x (f ⁻¹' U) :=
    ⟨hx,y,z,w,(L.move_edges a _ _).mp hy,(L.move_edges a _ _).mp hz,
      (L.move_edges a _ _).mp hw,hny,huz,hnw⟩
  obtain ⟨s,hs,hf,he⟩ := h _ ho
  let g := f.prodCongr f
  refine ⟨g '' s,?_,hf.image _, by rwa [ncard_image_of_injective _ g.injective]⟩
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs hp
  exact ⟨h₁,(L.move_edges a _ _).mpr h₂,h₃,L.move_disk a _ _ _ h₄⟩

variable [Fintype ι] [IsAddTorsionFree A]

theorem uniform_witness (hq : 3 ≤ Fintype.card ι) (hd : L.TwoDirections) :
    ∃ r, ∀ x U, Crossing L.graph x U → Witness L.graph x (2*Fintype.card ι) r U := by
  have h := L.global_cut hq hd
  choose r hr using fun j : Fin b => h.radius (0,j) (fun t => (L.size _ t).1)
  refine ⟨Finset.univ.sup r,?_⟩
  rintro ⟨a,j⟩ U hc
  have he : translateLayer a (0,j) = (a,j) := Prod.ext (add_zero a) rfl
  rw [← he] at hc ⊢
  exact (L.move_witness a (hr j) U hc).mono (Finset.le_sup (f := r) (Finset.mem_univ _))

theorem reduction {m : ℕ} (hq : 3 ≤ Fintype.card ι) (hd : L.TwoDirections)
    (g : ℕ → Equiv.Perm (A × Fin b))
    (hadj : ∀ i < 2*m, ∀ x, L.graph.Adj (g i x) (g (i+1) x))
    (hclose : ∀ x, L.graph.Adj (g 0 x) (g (2*m) x)) :
    ∃ R, ∀ (E : SimpleGraph (A × Fin b)) (x : A × Fin b),
      E ≤ L.graph → 3 ≤ (E.neighborSet x).ncard →
      (∀ y ∈ disk L.graph x R, 0 < (E.neighborSet y).ncard) →
      ∃ F : SimpleGraph (A × Fin b), Reduces L.graph E F x R := by
  have hf := fun x t => (L.size x t).1
  obtain ⟨r,hr⟩ := L.uniform_witness hq hd
  apply uniform (k := b * Fintype.card ι) (by omega) (show 2 ≤ r+2 by omega)
    L.degree (odd_walk_gain g hadj hclose) (uniform_cut hr hf) hf
  intro x t
  exact (L.size x t).2.trans (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ (by omega : 0 < Fintype.card ι)))

end Layers
end RegularDissection.Matching
