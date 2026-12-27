import RegularDissection.Transport

/-! Jointly refine the source and target cells of a pairing. -/
noncomputable section
open Pentagon Set Filter
namespace RegularDissection.Blocks
variable {ι : Type} [Fintype ι] {C : ι → Set Plane} {T E : Set Plane}

theorem transfer_target (hc : (∑ i, ink (C i)) =ᶠ[residual Plane] ink T)
    (f : ι → Motion) (g : Motion) (he : E ⊆ T) :
    transfer C f (ink (g '' E)) =ᶠ[residual Plane]
      ∑ i, ∑ j, ink (f j '' (g '' ((C i ∩ E) ∩ g ⁻¹' C j))) := by
  have hs : g '' E ⊆ g.symm ⁻¹' T := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_preimage,IsometryEquiv.symm_apply_apply]
    exact he hx
  have eq (j i : ι) : (C j ∩ g '' E) ∩ g.symm ⁻¹' C i = g '' ((C i ∩ E) ∩ g ⁻¹' C j) := by
    ext y
    constructor
    · rintro ⟨⟨hy,x,hx,rfl⟩,hi⟩
      rw [mem_preimage,IsometryEquiv.symm_apply_apply] at hi
      exact ⟨x,⟨⟨hi,hx⟩,hy⟩,rfl⟩
    rintro ⟨x,⟨⟨hi,hx⟩,hj⟩,rfl⟩
    exact ⟨⟨hj,mem_image_of_mem _ hx⟩,by rwa [mem_preimage,IsometryEquiv.symm_apply_apply]⟩
  rw [Finset.sum_comm]
  simpa only [eq] using transfer_split hc f g.symm hs

namespace Steps
variable {a b : ℕ} [NeZero a] [NeZero b] {D : Steps a b} {d s : ℝ}

theorem joint (hc : (∑ i, ink (C i)) =ᶠ[residual Plane] ink T)
    (f : ι → Motion) (g : Motion) (he : E ⊆ T) (hk : E ⊆ g ⁻¹' T)
    (h : ∀ i j, let A := (C i ∩ E) ∩ g ⁻¹' C j
      D.Linked s d (f i '' A) (f j '' (g '' A))) :
    D.Boundary s d (copies a b (transfer C f (ink E + ink (g '' E)))) := by
  let A (i j : ι) := (C i ∩ E) ∩ g ⁻¹' C j
  let u (i j : ι) := ink (f i '' A i j)
  let v (i j : ι) := ink (f j '' (g '' A i j))
  have hv : D.Boundary s d (∑ i, ∑ j, (expand a b (u i j) + expand a b (v i j))) :=
    Boundary.sum _ fun i => Boundary.sum _ fun j => h i j
  simp only [Finset.sum_add_distrib,← map_sum,← map_add] at hv
  apply hv.congr
  rw [map_add (transfer C f)]
  exact copies_congr (a := a) (b := b) (((transfer_split hc f g hk).add (transfer_target hc f g he)).symm)

end Steps
end RegularDissection.Blocks
