import RegularDissection.OscScalar28

open MeasureTheory Finset
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} (R : Schedule G) {f : ℂ → ℝ} {j : ℤ}

def budget (M U L e : ℝ) :=
  1.03 * (U + e * (17 * (M * volume.real (R.region 0)) + 4.02*L))

/-- Only the original density is required to have a rate of oscillation.
    Earlier steps are tested at exactly the radius needed in the last step. -/
theorem decay (support : Kernel.available G (R.region 0) j f)
    {M U L e C : ℝ} (bound : ∀ x, |f x| ≤ M)
    (hf : Integrable f) (zero : (∫ x, f x) = 0) (l1 : (∫ x, |f x|) ≤ L)
    (small : e ≤ 0.00007)
    (rad : ∀ i, 0 < (R.K i).w ∧ (R.K i).w/G.s ≤ e*0.35^i)
    (oscill : ∀ i, Integrable (osc (R.K i).w f) ∧
      (∫ x, osc (R.K i).w f x) ≤ U * 0.35^i)
    (cn : 0 ≤ C) (lim : R.budget M U L e ≤ C) (i : ℕ) :
    ∀ x, |R.state j f i x| ≤ ceiling G M C i := by
  have hs := G.hs
  have hm := (abs_nonneg _).trans (bound 0)
  have ln := (integral_nonneg (fun x => abs_nonneg (f x))).trans l1
  have nn := mul_nonneg hm (show 0 ≤ volume.real (R.region 0) from measureReal_nonneg)
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact bound
    | succ i =>
      intro x
      obtain ⟨a,b⟩ := rad i
      obtain ⟨h,u⟩ := oscill i
      obtain ⟨h0,z,l⟩ := R.keep support hf i
      have c := (R.K i).small
      obtain ⟨h1,v⟩ := R.accumulated support a (by linarith only [c,hs]) h
        (M:=ceiling G M C) i (fun t ht => ih t (by omega))
      have t := (R.K i).approximation (R.covered support i) (ih i (by omega))
        a le_rfl c h0 h1 x
      rw [z,zero,mul_zero,sub_zero,abs_mul,abs_of_pos (body_area G)] at t
      rw [state,ceiling,le_div_iff₀ (body_area G),mul_comm]
      exact close nn cn ln (div_nonneg a.le hs.le) (by positivity) small b
        (R.short_sum hm cn i) (l.trans l1) (v.trans (add_le_add_left u _)) t lim

end RegularDissection.Frame.Central.Schedule
