import OddFour.Cells

/-! Identifying the closed prototype, even when the defining inequalities are strict. -/
open Set Filter Topology Pentagon
open OddFour (DenseTests AvoidsLines Rule Polygonal subset_of_generic)

namespace RegularDissection

/-- Discard isolated edges and points and then restore the boundary. -/
noncomputable def prototype (E : Set ℂ) : Set Plane :=
  closure (interior (complexToPlane.symm ⁻¹' E))

variable {F : Filter ℂ} {E : Set ℂ} {P : Set Plane}

private theorem locally_constant {p : ℂ → Prop} (ha : AvoidsLines F) (h : Rule p) :
    ∀ᶠ z in F, ∀ᶠ x in 𝓝 (complexToPlane z), p (complexToPlane.symm x) ↔ p z := by
  induction h with
  | @lt l hl =>
    by_cases hn : ∃ z, l z ≠ 0
    · filter_upwards [ha hl hn] with z hz
      have ht : Tendsto (fun x => l (complexToPlane.symm x)) (𝓝 (complexToPlane z))
          (𝓝 (l z)) := by
        have hc : Continuous (fun x => l (complexToPlane.symm x)) := OddFour.cut_cont ⟨l, hl⟩
        simpa only [LinearIsometryEquiv.symm_apply_apply] using
          hc.continuousAt (x := complexToPlane z) |>.tendsto
      rcases hz.lt_or_gt with h | h
      · exact (ht.eventually (gt_mem_nhds h)).mono fun _ hx => iff_of_false hx.not_gt h.not_gt
      · exact (ht.eventually (lt_mem_nhds h)).mono fun _ hx => iff_of_true hx h
    push Not at hn
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp [hn]
  | neg _ ih =>
    exact ih.mono fun _ h => h.mono fun _ he => not_congr he
  | both _ _ ih ik =>
    filter_upwards [ih, ik] with z h k
    filter_upwards [h, k] with x hx kx
    exact and_congr hx kx

theorem prototype_eq (hd : DenseTests F) (ha : AvoidsLines F)
    (hr : Rule (· ∈ E)) (hp : Polygonal P)
    (he : ∀ᶠ z in F, complexToPlane z ∈ P ↔ z ∈ E) : P = prototype E := by
  have h : Dense {x | x ∈ P ↔ x ∈ prototype E} := by
    apply hd
    filter_upwards [he, locally_constant ha hr] with z hz hloc
    rw [hz]
    constructor
    · intro h
      exact subset_closure (mem_interior_iff_mem_nhds.mpr (hloc.mono fun _ hy => hy.mpr h))
    · intro hx
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hx _ hloc
      exact hy.mp (interior_subset hy' : y ∈ complexToPlane.symm ⁻¹' E)
  exact Subset.antisymm
    (subset_of_generic h hp.closure_interior isClosed_closure fun _ hx => hx.mp)
    (subset_of_generic h closure_interior_idem hp.closed fun _ hx => hx.mpr)

end RegularDissection
