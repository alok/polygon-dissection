import RegularDissection.Boundary

/-! The same finite piecewise motion can be applied to two endpoints.
Overlaps of images are always counted modulo two. -/
noncomputable section
open Pentagon Filter Set
open scoped Classical
namespace RegularDissection.Blocks

def transfer {ι : Type} [Fintype ι] (C : ι → Set Plane) (f : ι → Motion) :
    Signal →+ Signal where
  toFun u := ∑ i, push (f i) (ink (C i) * u)
  map_zero' := by
    funext x
    simp [Finset.sum_apply,push]
  map_add' u v := by
    funext x
    simp only [Finset.sum_apply,Pi.add_apply,Pi.mul_apply,push,mul_add,Finset.sum_add_distrib]

variable {ι : Type} [Fintype ι] {C : ι → Set Plane} {f : ι → Motion} {E T : Set Plane}

theorem sum_eventually {u v : ι → Signal} (h : ∀ i, u i =ᶠ[residual Plane] v i) :
    (∑ i, u i) =ᶠ[residual Plane] (∑ i, v i) := by
  have he : ∀ᶠ x in residual Plane, ∀ i, u i x = v i x := eventually_all.mpr h
  filter_upwards [he] with x hx
  rw [Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx i

theorem push_congr (g : Motion) {u v : Signal} (he : u =ᶠ[residual Plane] v) :
    push g u =ᶠ[residual Plane] push g v := residual_move g.symm (p := fun x => u x = v x) he

theorem push_sum (g : Motion) (u : ι → Signal) : push g (∑ i, u i) = ∑ i, push g (u i) := by
  funext x
  simp only [push,Finset.sum_apply]

theorem ink_inter (E F : Set Plane) : ink (E ∩ F) = ink E * ink F := by
  funext x
  by_cases he : x ∈ E <;> simp [ink,he]

theorem split_ink (hc : (∑ i, ink (C i)) =ᶠ[residual Plane] ink T) (g : Motion)
    (he : E ⊆ g ⁻¹' T) :
    ink E =ᶠ[residual Plane] ∑ i, ink (E ∩ g ⁻¹' C i) := by
  have h := residual_move g (p := fun x => (∑ i, ink (C i)) x = ink T x) hc
  filter_upwards [h] with x hx
  simp only [Finset.sum_apply,ink_inter,Pi.mul_apply,← Finset.mul_sum]
  rw [Finset.sum_apply] at hx
  change ink E x = ink E x * ∑ i, ink (C i) (g x)
  rw [hx]
  by_cases h : x ∈ E
  · have ht : g x ∈ T := he h
    simp [ink,ht]
  simp [ink,h]

theorem transfer_split (hc : (∑ i, ink (C i)) =ᶠ[residual Plane] ink T) (f : ι → Motion)
    (g : Motion) (he : E ⊆ g ⁻¹' T) :
    transfer C f (ink E) =ᶠ[residual Plane]
      ∑ i, ∑ j, ink (f i '' ((C i ∩ E) ∩ g ⁻¹' C j)) := by
  change (∑ i, push (f i) (ink (C i) * ink E)) =ᶠ[residual Plane] _
  apply sum_eventually
  intro i
  rw [← ink_inter]
  have h := push_congr (f i) (split_ink hc g (inter_subset_right.trans he : C i ∩ E ⊆ _))
  simpa only [push_sum,push_ink] using h

def expand (a b : ℕ) [NeZero b] : Signal →+ Signal where
  toFun := copies a b
  map_zero' := copies_zero
  map_add' := sum_copies

end RegularDissection.Blocks
