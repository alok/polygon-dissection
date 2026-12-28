import RegularDissection.StrictDarboux28
import Mathlib.MeasureTheory.Group.FundamentalDomain

open MeasureTheory Metric Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
variable {L : AddSubgroup ℂ} {W : Set ℂ}

/-- One finite set works for all the samples and cell integrals in a
    fundamental region, including samples just outside its boundary. -/
theorem lattice_window (L : AddSubgroup ℂ) [DiscreteTopology L] (x : ℂ) (R T : ℝ) :
    ∃ J : Finset L, ∀ l : L, l ∉ J → ∀ y : ℂ, ‖y‖ ≤ R → T < ‖x+(l:ℂ)+y‖ := by
  have c : IsClosed (L : Set ℂ) := AddSubgroup.isClosed_of_discreteTopology
  have k := c.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall (0:ℂ) (T+‖x‖+R))
  refine ⟨k.finite_of_discrete.toFinset,?_⟩
  intro l hl y hy
  by_contra! bad
  apply hl
  rw [Set.Finite.mem_toFinset,Set.mem_preimage,mem_closedBall,dist_zero_right]
  linarith only [bad,hy,(abs_le.mp (abs_norm_sub_norm_le (x+(l:ℂ)) (-y))).2,
    (abs_le.mp (abs_norm_sub_norm_le (l:ℂ) (-x))).2,
    show ‖x+(l:ℂ)- -y‖=‖x+(l:ℂ)+y‖ by rw [sub_neg_eq_add],
    show ‖(l:ℂ)- -x‖=‖x+(l:ℂ)‖ by rw [sub_neg_eq_add,add_comm],
    norm_neg x,norm_neg y]

theorem tile_integral [Countable L] (h : IsAddFundamentalDomain L W volume)
    {f : ℂ → ℝ} (hf : Integrable f) (x : ℂ) {J : Finset L}
    (off : ∀ l : L, l ∉ J → ∀ y ∈ W, f (x+(l:ℂ)+y)=0) :
    (∫ y, f y) = ∑ l ∈ J, ∫ y in W, f (x+(l:ℂ)+y) := by
  have k : Integrable (fun y => f (x+y)) :=
    (measurePreserving_add_left volume x).integrable_comp_of_integrable hf
  rw [← integral_add_left_eq_self f x,h.integral_eq_tsum'' _ k]
  simp only [AddSubgroup.vadd_def,vadd_eq_add,← add_assoc]
  exact tsum_eq_sum (fun l hl => setIntegral_eq_zero_of_forall_eq_zero (off l hl))

end RegularDissection.Frame.Central
