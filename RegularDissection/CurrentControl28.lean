import RegularDissection.CurrentBalance28

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.IntegerPath
open Direct Central Central.Schedule
variable {G : Diagram} {m : ℕ} [NeZero m]
  {s : Fin m → ℂ → ℤ} {v : Fin m → ℂ → ℝ} {ε : ℝ}

theorem spread_active (stable : Stable G m)
    (supp : ∀ a x, s a x ≠ 0 → G.active a.val x)
    (a : Fin m) (x : ℂ) (ne : spread G s a x ≠ 0) : G.active a.val x := by
  by_contra bad
  refine ne (sum_eq_zero (fun j _ => ?_))
  by_contra h
  exact bad ((stable j a x).mpr (supp _ _ h))

omit [NeZero m] in
theorem bound_all (reg : ∀ a, Simple (s a)) : ∃ M : ℝ, ∀ a x, |(s a x:ℝ)| ≤ M := by
  choose N h using fun a => (reg a).bound
  refine ⟨∑ a, |(N a:ℝ)|, fun a x => ?_⟩
  have t : |(s a x:ℝ)| ≤ (N a:ℝ) := by exact_mod_cast h a x
  exact (t.trans (le_abs_self _)).trans (single_le_sum (f:=fun i => |(N i:ℝ)|)
    (fun _ _ => abs_nonneg _) (mem_univ a))

theorem control {T : ℝ}
    (dom : ∀ i x, x ∈ G.S i → ‖x‖ ≤ T)
    (stable : Stable G m)
    (reg : ∀ a, Simple (s a)) (supp : ∀ a x, s a x ≠ 0 → G.active a.val x)
    (flow : UnitFlow G m ε v) (cont : ∀ a, AlmostContinuous (v a)) :
    ∃ M : ℝ, (∀ a, AlmostContinuous (defect G s v a)) ∧
      (∀ a x, |defect G s v a x| ≤ M) ∧ (∀ a x, defect G s v a x ≠ 0 → ‖x‖ ≤ T) := by
  have rs (a : Fin m) := spread_simple (G:=G) reg a
  obtain ⟨M,hM⟩ := bound_all rs
  refine ⟨M + (1+((m:ℝ)+1)*|ε|),fun a => (rs a).regular.sub (cont a),
    fun a x => (abs_sub _ _).trans (add_le_add (hM a x) (flow.bound a x)),?_⟩
  intro a x ne
  by_cases h : spread G s a x = 0
  · apply flow.support dom a x
    intro z
    exact ne (by simp [defect,h,z])
  exact dom _ _ (spread_active stable supp a x h).1

end RegularDissection.Frame.IntegerPath
