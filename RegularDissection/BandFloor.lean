import RegularDissection.BandCuts

/-! Integer floors of affine functions give finite cuts of one square. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {S : Set XY} {f : XY → ℝ}

theorem Aff.continuous (hf : Aff f) : Continuous f := by
  obtain ⟨a,b,c,h⟩ := hf Complex.re Complex.im OddFour.Form.re OddFour.Form.im
  have he : f = fun p => a*p.1 + b*p.2 + c := by
    funext p
    exact h ⟨p.1,p.2⟩
  rw [he]
  fun_prop

theorem Aff.floor_set (hf : Aff f) (j : ℤ) : Shape {p | ⌊f p⌋ = j} := by
  simp only [Int.floor_eq_iff]
  exact ((Aff.const j).le hf).inter (hf.lt (Aff.const (j+1)))

theorem Aff.finite_floor (hf : Aff f) (hu : S ⊆ unit) :
    ((fun p => ⌊f p⌋) '' S).Finite := by
  have hs : S ⊆ Icc ((0,0):XY) (1,1) := by
    intro p hp
    obtain ⟨⟨h₀,h₁⟩,h₂,h₃⟩ := hu hp
    exact ⟨⟨h₀,h₂⟩,h₁.le,h₃.le⟩
  have hc := (isCompact_Icc (a := ((0,0):XY)) (b := (1,1))).image hf.continuous
  obtain ⟨a,ha⟩ := hc.bddBelow
  obtain ⟨b,hb⟩ := hc.bddAbove
  apply (finite_Icc ⌊a⌋ ⌊b⌋).subset
  rintro _ ⟨p,hp,rfl⟩
  have h := mem_image_of_mem f (hs hp)
  exact ⟨Int.floor_mono (ha h),Int.floor_mono (hb h)⟩

theorem Cut.floor (hs : Shape S) (hu : S ⊆ unit) (hf : Aff f) :
    Cut (fun T => ∃ j, ∀ p ∈ T, ⌊f p⌋ = j) S :=
  Cut.values hs _ (hf.finite_floor hu) hf.floor_set

theorem Cut.every {ι : Type*} {P : ι → Set XY → Prop} (s : Finset ι)
    (h : ∀ i, ∀ T ⊆ S, Shape T → Cut (P i) T)
    (hd : ∀ i, ∀ T U : Set XY, T ⊆ U → P i U → P i T)
    (hs : Shape S) : Cut (fun T => ∀ i ∈ s, P i T) S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .leaf hs (by simp)
  | @insert i s hi ih =>
    apply ih.refine
    intro T ht hT hP
    apply (h i T ht hT).refine
    intro U hu hU hi'
    apply Cut.leaf hU
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hi'
    exact hd j U T hu (hP j hj)

end RegularDissection.Bands
