import RegularDissection.Dense
import RegularDissection.Prototype

/-! From a finite Boolean combination of affine inequalities to an actual dissection.
The dense set of test points need not be invariant under any motion. -/
noncomputable section
open Set Filter Pentagon
open OddFour (DenseTests AvoidsLines Rule Form polygonize)
open scoped Classical

namespace RegularDissection
variable {ι : Type*} {B T : Set Plane} {E : Set ℂ} {f : ι → (Plane ≃ᵢ Plane)}

/-- A property of test points may lose a closed set with empty interior. -/
private def tests (B : Set Plane) : Filter Plane where
  sets := {s | ∃ U, IsOpen U ∧ Dense U ∧ U ∩ B ⊆ s}
  univ_sets := ⟨univ, isOpen_univ, dense_univ, subset_univ _⟩
  sets_of_superset := by
    rintro s t ⟨U, ho, hd, h⟩ hst
    exact ⟨U, ho, hd, h.trans hst⟩
  inter_sets := by
    rintro s t ⟨U, ho, hd, hs⟩ ⟨V, ho', hd', ht⟩
    exact ⟨U ∩ V, ho.inter ho', hd.inter_of_isOpen_left hd' ho,
      fun _ h => ⟨hs ⟨h.1.1, h.2⟩, ht ⟨h.1.2, h.2⟩⟩⟩

private theorem tested {p : Plane → Prop} (hb : Dense B) (hp : ∀ᶠ x in tests B, p x) :
    Dense {x | p x} := by
  obtain ⟨U, ho, hd, h⟩ := hp
  exact (hd.inter_of_isOpen_left hb ho).mono h

private theorem on_tests {p : Plane → Prop} (h : ∀ x ∈ B, p x) : ∀ᶠ x in tests B, p x :=
  ⟨univ, isOpen_univ, dense_univ, fun x hx => h x hx.2⟩

/-- Transform the *same* tests by each inverse motion. -/
private def inverseTests (B : Set Plane) (f : ι → (Plane ≃ᵢ Plane)) : Filter ℂ :=
  ⨆ i, Filter.map (fun x => complexToPlane.symm ((f i).symm x)) (tests B)

private theorem inverse_dense [Nonempty ι] (hb : Dense B) :
    DenseTests (inverseTests B f) := by
  intro p hp
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := eventually_map.mp (eventually_iSup.mp hp i)
  have hd := tested hb (p := fun x => p ((f i).symm x)) (by simpa only
    [LinearIsometryEquiv.apply_symm_apply] using hi)
  have h := hd.preimage (f i).toHomeomorph.isOpenMap
  exact h.mono fun x hx => by
    change p ((f i).symm (f i x)) at hx
    simpa using hx

private theorem inverse_avoids : AvoidsLines (inverseTests B f) := by
  intro l hl hn
  refine eventually_iSup.mpr fun i => eventually_map.mpr ?_
  by_cases hp : ∃ z, l z = 0
  · obtain ⟨p, hp⟩ := hp
    obtain ⟨a, b, c, he⟩ := hl
    obtain ⟨q, hq⟩ := hn
    let u := complexToPlane p
    let v := u + !₂[b,-a]
    have huv : u ≠ v := by
      intro h
      have h₁ : b = 0 := congrArg (fun t : Plane => t 0) (left_eq_add.mp h)
      have h₂ : -a = 0 := congrArg (fun t : Plane => t 1) (left_eq_add.mp h)
      apply hq
      simpa [he, h₁, neg_eq_zero.mp h₂] using hp
    have hd : Dense {y | planeSide u v y ≠ 0} :=
      dense_iff_inter_open.mpr fun _ ho hU => (open_inter_compl_line_nonempty ho hU huv).2
    have ho := isOpen_ne_fun (continuous_planeSide u v) (continuous_const (y := (0 : ℝ)))
    refine ⟨_, ho.preimage (f i).symm.continuous,
      hd.preimage (f i).symm.toHomeomorph.isOpenMap, ?_⟩
    intro x hx hz
    apply hx.1
    let z := complexToPlane.symm ((f i).symm x)
    change l z = 0 at hz
    change planeSide u v ((f i).symm x) = 0
    rw [← show complexToPlane z = (f i).symm x from complexToPlane.apply_symm_apply _]
    simp only [planeSide, planeDet, v, u, add_sub_cancel_left, plane_sub_apply,
      plane_vec_zero, plane_vec_one, complexToPlane_apply_zero, complexToPlane_apply_one]
    rw [he] at hp hz
    linear_combination hz - hp
  exact Eventually.of_forall fun _ => not_exists.mp hp _

/-- Count inverse images in the proposed set, expressed in complex coordinates. -/
def hits [Fintype ι] (f : ι → (Plane ≃ᵢ Plane)) (E : Set ℂ) (x : Plane) : ℕ :=
  (Finset.univ.filter fun i => complexToPlane.symm ((f i).symm x) ∈ E).card

/-- No identity motion, invariant dense set, or a priori bound on E is required. -/
theorem dissection_of_rule [Fintype ι] (ht : IsCompact T)
    (hreg : closure (interior T) = T) (hne : (interior T).Nonempty)
    (hr : Rule (· ∈ E)) (hb : Dense B)
    (hc : ∀ x ∈ B, hits f E x = T.indicator (fun _ => 1) x) :
    Dissects T (prototype E) f := by
  have covered : ∀ᶠ x in tests B,
      x ∈ T ↔ ∃ i, complexToPlane.symm ((f i).symm x) ∈ E := by
    apply on_tests
    intro x hx
    have hh : x ∈ T ↔ 0 < hits f E x := by
      rw [hc x hx, Set.indicator]; split <;> simp [*]
    simpa only [hits, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ,
      true_and] using hh
  have : Nonempty ι := by
    obtain ⟨x, hx, h⟩ := (tested hb covered).inter_open_nonempty _ isOpen_interior hne
    exact ⟨(h.mp (interior_subset hx)).choose⟩
  let K := ⋃ i, (f i).symm '' T
  have hk : IsCompact K := isCompact_iUnion fun i => ht.image (f i).symm.continuous
  have bound : ∀ᶠ z in inverseTests B f, z ∈ E → complexToPlane z ∈ K := by
    refine eventually_iSup.mpr fun i => eventually_map.mpr ?_
    filter_upwards [covered] with x hx hz
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact mem_iUnion.mpr ⟨i, x, hx.mpr ⟨i, hz⟩, rfl⟩
  have used : ¬ ∀ᶠ z in inverseTests B f, z ∉ E := by
    intro hm
    have miss : ∀ᶠ x in tests B, ∀ i, complexToPlane.symm ((f i).symm x) ∉ E :=
      eventually_all.mpr fun i => eventually_map.mp (eventually_iSup.mp hm i)
    have hd := tested hb (covered.and miss)
    obtain ⟨x, hx, h, h'⟩ := hd.inter_open_nonempty _ isOpen_interior hne
    obtain ⟨i, hi⟩ := h.mp (interior_subset hx)
    exact h' i hi
  obtain ⟨P, hp, agree⟩ := polygonize (inverse_dense hb) inverse_avoids hk hr bound used
  have he : ∀ᶠ x in tests B, ∀ i, (f i).symm x ∈ P ↔
      complexToPlane.symm ((f i).symm x) ∈ E := by
    refine eventually_all.mpr fun i => ?_
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      eventually_map.mp (eventually_iSup.mp agree i)
  rw [← prototype_eq (inverse_dense hb) inverse_avoids hr hp agree]
  refine dissects_of_count hp hreg (tested hb (he.and (on_tests hc))) ?_
  rintro x ⟨h, h'⟩
  rw [← h', hits]
  congr 1
  exact Finset.filter_congr fun i _ => h i

end RegularDissection
