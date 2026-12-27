import RegularDissection.RayFamily
import RegularDissection.LatticeTriangle

/-! Keep a finite set of grid points together with the exact contribution
of their orbits. No assumption on fundamental domains is needed yet. -/
noncomputable section
open Pentagon Set
namespace RegularDissection.Tri
variable {n s : ℕ} {A : Plane} {F : Point → Weight} {S T : Set Point}

def Pack (n s : ℕ) (A : Plane) (F : Point → Weight) (S : Set Point) : Prop :=
  ∃ t : Finset Point, ↑t = S ∧ Fits n s A (∑ x ∈ t, dihedralSum n (F x))

theorem Pack.empty : Pack n s A F ∅ := by
  refine ⟨∅,Finset.coe_empty,?_⟩
  have he : Fits n s A (∑ _i : Fin 0, (0 : Weight)) :=
    Fits.sum fun i => Fin.elim0 i
  simpa using he

theorem Pack.of_index {ι : Type} [Fintype ι] (a : ι → Point)
    (ha : Function.Injective a) (he : range a = S)
    (h : Fits n s A (∑ i, dihedralSum n (F (a i)))) : Pack n s A F S := by
  classical
  exact ⟨Finset.univ.image a,by simp [he],by rwa [Finset.sum_image ha.injOn]⟩

theorem Pack.union (h : Pack n s A F S) (h' : Pack n s A F T) (hd : Disjoint S T) :
    Pack n s A F (S ∪ T) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := h'
  refine ⟨u ∪ v,Finset.coe_union _ _,?_⟩
  rw [Finset.sum_union (Finset.disjoint_coe.mp hd)]
  exact hu.add hv

theorem Pack.image (a : Point → Point) (ha : Function.Injective a)
    (h : Pack n s A (F ∘ a) S) : Pack n s A F (a '' S) := by
  obtain ⟨u,rfl,hu⟩ := h
  exact ⟨u.image a,Finset.coe_image,by rw [Finset.sum_image ha.injOn]; exact hu⟩

theorem Pack.orbit {t : Finset Point} (h : Pack n s A F S) (ht : ↑t = S) :
    OrbitTiling n (rays n s A) (∑ x ∈ t, F x) := by
  obtain ⟨u,hu,h⟩ := h
  have he : t = u := Finset.coe_injective (ht.trans hu.symm)
  subst t
  rw [← Finset.sum_attach] at h ⊢
  change Fits n s A (∑ x : u, dihedralSum n (F x)) at h
  rw [← dihedralSum_sum] at h
  exact h.orbit

end RegularDissection.Tri
