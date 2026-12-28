import RegularDissection.CurrentControl28

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.IntegerPath
open Direct Central Central.Schedule

/-- Obtain an integer weight on the physical edges and a bounded family of
rectangle approximations.  A coset with exact endpoint multiplicities loses
no weight at its transverse edges. -/
theorem Has.circles {G : Diagram} {m : ℕ} [NeZero m] {P Q : Sheet}
    {ι : Type*} {p : ι → ℂ} {T ε : ℝ} {v : Fin m → ℂ → ℝ}
    {L : AddSubgroup ℂ} [DiscreteTopology L] [Countable L] {W : Set ℂ}
    (pair : Has G m P Q)
    (dense : DenseRange p) (dom : IsAddFundamentalDomain L W volume)
    (compact : IsCompact (closure W)) (meas : MeasurableSet W)
    (c : Cycle G m) (stable : Stable G m)
    (bounded : ∀ i x, x ∈ G.S i → ‖x‖ ≤ T)
    (flow : UnitFlow G m ε v) (pos : 0 < ε) (cont : ∀ a, AlmostContinuous (v a))
    (good : ∀ᵐ x : ℂ, Good G m P Q x) :
    let u := Central.symm G v
    UnitFlow G m ε u ∧ ∃ s : Fin m → ℂ → ℤ,
      (∀ a, Simple (s a)) ∧ (∀ a x, s a x ≠ 0 → G.active a.val x) ∧
      (∀ j a : Fin m, ∀ x, s (j+a) (G.rot j.val x) = s a x) ∧
      (∀ i x, (∑ a ∈ labels m G.p i, s a x) = orbit G m P i x) ∧
      (∀ i y, (∑ a ∈ labels m G.q i, s a (y-ray G.z G.t a.val)) = orbit G m Q i y) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ I : Finset ι, ∃ w : ι → Fin m → ℂ → ℝ,
      (∀ i a x (l : L), w i a (x+l) = w i a x) ∧
      (∀ i x, (∀ l : L, Good G m P Q (x+l)) →
        (∑ a, (w i a (x-ray G.z G.t a.val) - w i a x)) = 0) ∧
      (∀ a x, |periodSum L (fun y => (s a y:ℝ)-u a y) x -
        ∑ i ∈ I, (w i a x - w i a (x+p i))| < δ) ∧
      (∀ a x, (∑ i ∈ I, (|w i a x| + |w i a (x+p i)|)) ≤ 2*C) ∧
      (∀ x, (∑ i ∈ I, ∑ a, (|w i a (x-ray G.z G.t a.val)| + |w i a x|))
        ≤ m * (2*C)) := by
  intro u
  obtain ⟨s,simple,onEdge,row,col⟩ := pair
  have avg : UnitFlow G m ε u := c.average stable flow pos
  refine ⟨avg,spread G s,spread_simple simple,spread_active stable onEdge,
    c.spread_fixed s,c.spread_rows row,c.spread_cols col,?_⟩
  obtain ⟨M,reg,size,supp⟩ := control bounded stable simple onEdge avg (symm_reg G cont)
  have int (a) := (reg a).integrable (size a) (supp a)
  have zero := c.mean s v int (good.mono fun _ hx => (c.layers row col avg hx).1)
  obtain ⟨C,hC,approx⟩ := rectangles_on (r:=fun a : Fin m => ray G.z G.t a.val)
    dense dom compact meas reg size supp zero
  refine ⟨C,hC,fun δ hd => ?_⟩
  obtain ⟨I,w,per,cancel,close,cost,aux⟩ := approx δ hd
  refine ⟨I,w,per,?_,close,cost,by simpa only [Fintype.card_fin] using aux⟩
  intro i x hx
  apply cancel
  intro l
  obtain ⟨a,b⟩ := c.layers row col avg (hx l)
  exact (labels_zero _ a).trans (labels_zero _ b).symm

end RegularDissection.Frame.IntegerPath
