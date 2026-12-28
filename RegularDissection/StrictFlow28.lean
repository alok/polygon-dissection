import RegularDissection.StrictActual28
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct Schedule

/-- No integrability hypothesis on the initial errors. The two-sided
    weights are continuous a.e. even when their level sets are curved. -/
theorem strict_flow {G : Diagram} {m n : ℕ} {c M U ε : ℝ}
    (hm : 0 < m) (hp : G.p ∣ m) (hq : G.q ∣ m) (ht : (m:ℝ)*G.t=2*Real.pi)
    (per : ∀ i j : ℤ, (m:ℤ) ∣ j-i → G.B j=G.B i)
    (fine : G.err ≤ G.s/104) (hc : 0 < c) (cap : c ≤ 1/6)
    (narrow : G.s ≤ c/500) (len : |‖G.z‖-0.575| ≤ G.s)
    (strip : ∀ j y, innerR c+G.s ≤ ‖y‖ → ‖y‖ ≤ outerR c-G.s → y ∈ G.S j)
    (far : ∀ j y, outerR c+G.s ≤ ‖y‖ → ‖y‖ ≤ 1-G.s → y ∈ G.B j)
    (hn : 0 < n) (u f : Fin m → ℂ → ℝ)
    (src : ∀ j x, f j x ≠ 0 → x ∈ G.S j.val)
    (support : ∀ j, near_source c G.s (f j))
    (hm' : 0 ≤ M) (hu : 0 ≤ U) (bound : ∀ j x, |f j x| ≤ M)
    (zero : ∀ j, (∫ x, f j x) = 0)
    (oscill : ∀ j, fifth (1.5*G.err*G.step^n) U (f j))
    (domain : ∀ j x, x ∈ G.S j → ‖x‖ ≤ 2*‖G.z‖)
    (pos : 0 ≤ ε) (init : ∀ a, AlmostContinuous (u a))
    (room : ∀ a : Fin m, ∀ x, if G.edge a.val x (x+ray G.z G.t a.val) then
      (2:ℝ)^n / volume.real (body G) * (4.3*M*c*area 1 + 113*U)+ε ≤ u a x else u a x = 0)
    (err : ∀ i x, (∑ a ∈ labels m G.p i, (u a x+f a x)) = if x ∈ G.S i then 1 else 0)
    (exactT : ∀ i y, (∑ a ∈ labels m G.q i, u a (y-ray G.z G.t a.val)) =
      if y ∈ G.B i then 1 else 0) :
    ∃ v, UnitFlow G m ε v ∧ ∀ a : Fin m, AlmostContinuous (v a) ∧ Integrable (v a) ∧
      ∀ x, if G.edge a.val x (x+ray G.z G.t a.val)
        then ε ≤ v a x ∧ v a x ≤ 1-1039*ε else v a x = 0 := by
  obtain ⟨R,_,h⟩ := route fine hc cap narrow len strip far n hn
  obtain ⟨hd,_,hs⟩ := accuracy G fine hn
  have inReg (j) : AlmostContinuous (f j) ∧ Integrable (f j) :=
    (oscill j).regular hd hu (G.single_step fine).1 hs (bound j)
      (fun x hx => first_radius G hc cap narrow len _ (initial G.hs (support j) x hx))
  have r := h m f M U src support hm' hu bound (fun j => (inReg j).2) zero oscill
  let v := fun a : Fin m => fun x => u a x + R.correction f a.val x
  have flow : UnitFlow G m ε v := r.fix hm hp hq ht per u room err exactT
  refine ⟨v,flow,?_⟩
  intro a
  have reg : AlmostContinuous (v a) := (init a).add (r.regular (fun j => (inReg j).1) _)
  have strict (x) : if G.edge a.val x (x+ray G.z G.t a.val)
      then ε ≤ v a x ∧ v a x ≤ 1-1039*ε else v a x = 0 := by
    split
    · rename_i g
      exact flow.strict pos hp ht fine a g (domain _ _ g.1)
    · rename_i g
      simpa only [ite_eq_right g] using flow.1 a x
  refine ⟨reg,reg.integrable (M:=1) (T:=2*‖G.z‖) ?_ ?_,strict⟩
  · intro x
    have t := strict x
    split at t
    · rw [abs_of_nonneg (pos.trans t.1)]
      linarith only [t.2,pos]
    · rw [t,abs_zero]; norm_num
  · intro x hx
    have t := strict x
    split at t
    · rename_i g
      exact domain _ _ g.1
    · exact (hx t).elim

end RegularDissection.Frame.Central
