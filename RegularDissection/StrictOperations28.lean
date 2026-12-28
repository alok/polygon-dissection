import RegularDissection.StrictInput28
import Mathlib.Analysis.Convex.Measure

open MeasureTheory Filter Finset
open scoped Classical Topology
noncomputable section
namespace RegularDissection.Frame.Central.AlmostContinuous

variable {f g : ℂ → ℝ}

theorem const (c : ℝ) : AlmostContinuous (fun _ => c) :=
  Eventually.of_forall fun _ => continuousAt_const

theorem add (a : AlmostContinuous f) (b : AlmostContinuous g) :
    AlmostContinuous fun x => f x+g x :=
  (a.and b).mono fun _ t => t.1.add t.2

theorem sub (a : AlmostContinuous f) (b : AlmostContinuous g) :
    AlmostContinuous fun x => f x-g x :=
  (a.and b).mono fun _ t => t.1.sub t.2

theorem mul (a : AlmostContinuous f) (b : AlmostContinuous g) :
    AlmostContinuous fun x => f x*g x :=
  (a.and b).mono fun _ t => t.1.mul t.2

theorem shift (a : AlmostContinuous f) (t : ℂ) :
    AlmostContinuous fun x => f (x+t) := by
  have p := (measurePreserving_add_right volume t).quasiMeasurePreserving.tendsto_ae
  have q : ∀ᵐ x : ℂ, ContinuousAt f (x+t) := p.eventually a
  exact q.mono fun x h => h.comp (f:=fun y => y+t) (continuousAt_id.add continuousAt_const)

theorem sum {ι : Type*} {F : ι → ℂ → ℝ} (I : Finset ι)
    (h : ∀ i ∈ I, AlmostContinuous (F i)) :
    AlmostContinuous fun x => ∑ i ∈ I, F i x := by
  induction I using Finset.induction_on with
  | empty => simpa only [sum_empty] using const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem gate (a : AlmostContinuous f) {S : Set ℂ} (hs : volume (frontier S)=0) :
    AlmostContinuous (fun x => if x ∈ S then f x else 0) := by
  have av : ∀ᵐ x : ℂ, x ∉ frontier S := by simpa [ae_iff] using hs
  unfold AlmostContinuous at *
  filter_upwards [a,av] with x hx h
  by_cases b : x ∈ S
  · have t : x ∈ interior S := by
      by_contra k
      exact h ⟨subset_closure b,k⟩
    apply hx.congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp t] with y hy
    simp [hy]
  · have t : x ∈ (closure S)ᶜ := fun e => h ⟨e,fun k => b (interior_subset k)⟩
    apply (continuousAt_const (y:= (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds t] with y hy
    have z : y ∉ S := fun r => hy (subset_closure r)
    simp [z]

theorem convex_gate (a : AlmostContinuous f) {S : Set ℂ} (hs : Convex ℝ S) :
    AlmostContinuous (fun x => if x ∈ S then f x else 0) :=
  a.gate (hs.addHaar_frontier volume)

end RegularDissection.Frame.Central.AlmostContinuous
