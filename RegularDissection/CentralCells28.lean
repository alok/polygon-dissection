import RegularDissection.CentralMass28
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Metric
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central

variable {ι : Type*} {I : Finset ι} {p : ι → ℂ} {w : ℝ} {W : Set ℂ}

structure Cells (I : Finset ι) (p : ι → ℂ) (w : ℝ) (W : Set ℂ) (E : ι → Set ℂ) : Prop where
  measurable : ∀ i ∈ I, MeasurableSet (E i)
  near : ∀ i ∈ I, ∀ u ∈ E i, ‖p i-u‖ < w
  partition : ⋃ i ∈ I, E i = W
  separate : Set.PairwiseDisjoint (↑I : Set ι) E

theorem divide (meas : MeasurableSet W)
    (cover : ∀ u ∈ W, ∃ i ∈ I, ‖p i-u‖ < w) : ∃ E, Cells I p w W E := by
  induction I using Finset.induction_on generalizing W with
  | empty =>
    have e : W=∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu => by
      obtain ⟨i,hi,_⟩ := cover u hu
      simp at hi
    refine ⟨fun _ => ∅,by simp,by simp,by simp [e],?_⟩
    intro i hi
    simp at hi
  | @insert a I ha ih =>
    let A := ball (p a) w
    obtain ⟨E,h⟩ := ih (meas.diff measurableSet_ball) (by
      intro u hu
      obtain ⟨i,hi,t⟩ := cover u hu.1
      rcases Finset.mem_insert.mp hi with rfl|b
      · exact (hu.2 (by rwa [mem_ball,dist_eq_norm,norm_sub_rev])).elim
      exact ⟨i,b,t⟩)
    let F := fun i => if i=a then W ∩ A else E i
    have eq (i) (hi : i ∈ I) : F i = E i :=
      by
        have t : i ≠ a := fun e => ha (e ▸ hi)
        simp [F,t]
    have ea : F a = W ∩ A := by simp [F]
    have sep (i) (hi : i ∈ I) : Disjoint (F a) (F i) := by
      rw [ea,eq i hi]
      apply Set.disjoint_left.mpr
      intro z hz ht
      have b : z ∈ ⋃ i ∈ I, E i := Set.mem_iUnion₂.mpr ⟨i,hi,ht⟩
      rw [h.partition] at b
      exact b.2 hz.2
    refine ⟨F,?_,?_,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|t
      · rw [ea]; exact meas.inter measurableSet_ball
      rw [eq i t]; exact h.measurable i t
    · intro i hi u hu
      rcases Finset.mem_insert.mp hi with rfl|t
      · rw [ea] at hu
        rw [norm_sub_rev,← dist_eq_norm]
        exact hu.2
      rw [eq i t] at hu
      exact h.near i t u hu
    · have union : (⋃ i ∈ I, F i) = W \ A := by
        rw [← h.partition]
        exact Set.iUnion₂_congr fun i hi => eq i hi
      rw [Finset.set_biUnion_insert,ea,union]
      exact Set.inter_union_sdiff W A
    · intro i hi j hj hne
      rcases Finset.mem_insert.mp hi with rfl|l <;> rcases Finset.mem_insert.mp hj with rfl|r
      · exact (hne rfl).elim
      · exact sep _ r
      · exact (sep _ l).symm
      · change Disjoint (F i) (F j)
        rw [eq i l,eq j r]; exact h.separate l r hne

end RegularDissection.Frame.Central
