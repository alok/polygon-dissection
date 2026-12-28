import RegularDissection.StrictDifference28

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct Schedule
variable {G : Diagram} {m : ℕ} [NeZero m] {s u : Fin m → ℂ → ℝ} {ε β : ℝ}

theorem fixed_difference (G : Diagram) (u : Fin m → ℂ → ℝ)
    (fixed : ∀ j a : Fin m, ∀ x, s (j+a) (G.rot j.val x)=s a x) :
    symm G (fun a x => s a x-u a x) = fun a x => s a x-symm G u a x := by
  funext a x
  unfold symm
  simp_rw [fixed]
  rw [sum_sub_distrib,mul_sub,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne m)]

/-- Start with the actual layer equations. The difference after
    rotation has zero integral separately in every periodized direction.
    For the auxiliary connectors no lattice basis or independence
    assumption is needed. -/
theorem flow_rectangles {ι : Type*} {p : ι → ℂ}
    {L : AddSubgroup ℂ} [DiscreteTopology L] [Countable L] {W : Set ℂ}
    (dense : DenseRange p) (dom : IsAddFundamentalDomain L W volume)
    (compact : IsCompact (closure W)) (meas : MeasurableSet W)
    (hp : G.p ∣ m) (hq : G.q ∣ m) (ht : (m:ℝ)*G.t=2*Real.pi)
    {T : ℝ} (bounded : ∀ j x, x ∈ G.S j → ‖x‖ ≤ T)
    (stable : ∀ j a : Fin m, ∀ x, G.edge a.val x (x+ray G.z G.t a.val) ↔
      G.edge (j+a).val (G.rot j.val x) (G.rot j.val x+ray G.z G.t (j+a).val))
    (original : UnitFlow G m ε u) (signed : UnitFlow G m β s)
    (fixed : ∀ j a : Fin m, ∀ x, s (j+a) (G.rot j.val x)=s a x)
    (reg : ∀ a, AlmostContinuous (s a)) (real : ∀ a, AlmostContinuous (u a)) :
    let v := symm G u
    UnitFlow G m ε v ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ I : Finset ι, ∃ w : ι → Fin m → ℂ → ℝ,
      (∀ i a x (l : L), w i a (x+l) = w i a x) ∧
      (∀ i x, (∑ a, (w i a (x-ray G.z G.t a.val) - w i a x)) = 0) ∧
      (∀ a x, |periodSum L (fun y => s a y-v a y) x -
        ∑ i ∈ I, (w i a x - w i a (x+p i))| < δ) ∧
      (∀ a x, (∑ i ∈ I, (|w i a x| + |w i a (x+p i)|)) ≤ 2*C) ∧
      (∀ x, (∑ i ∈ I, ∑ a, (|w i a (x-ray G.z G.t a.val)| + |w i a x|))
        ≤ m * (2*C)) := by
  intro v
  have hv := turn_flow hp hq ht stable original signed fixed
  have hr := symm_reg G real
  have zs (a) : (∫ x, s a x - v a x) = 0 := by
    have sint (a) := (reg a).integrable (signed.bound a) (signed.support bounded a)
    have uint (a) := (real a).integrable (original.bound a) (original.support bounded a)
    have z := symm_zero (D:=fun a x => s a x-u a x) G (fun j => (sint j).sub (uint j))
      (signed.diff_zero original).1 a
    rw [fixed_difference G u fixed] at z
    exact z
  have size (a : Fin m) (x : ℂ) :
      |s a x-v a x| ≤ (1+((m:ℝ)+1)*|β|)+(1+((m:ℝ)+1)*|ε|) :=
    (abs_sub _ _).trans (add_le_add (signed.bound a x) (hv.bound a x))
  have supp (a : Fin m) (x : ℂ) (h : s a x-v a x ≠ 0) : ‖x‖ ≤ T := by
    by_cases q : s a x = 0
    · apply hv.support bounded a x
      intro k
      exact h (sub_eq_zero.mpr (q.trans k.symm))
    exact signed.support bounded a x q
  obtain ⟨row,col⟩ := signed.diff_zero hv
  refine ⟨hv,?_⟩
  simpa only [Fintype.card_fin] using
    rectangles (r:=fun a : Fin m => ray G.z G.t a.val) (f:=fun a x => s a x-v a x)
      dense dom compact meas (fun a => (reg a).sub (hr a)) size supp
      (balance_layers (G:=G) row col) zs

end RegularDissection.Frame.Central
