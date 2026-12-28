import RegularDissection.StrictUniform28

open MeasureTheory Metric Filter
noncomputable section
namespace RegularDissection.Frame.Central

/-- Bounded functions of bounded support are a.e. continuous as soon as
    the integrals of their ball oscillations tend to zero along *some*
    sequence. No continuity or even measurability is needed at input. -/
theorem ae_of_osc {f : ℂ → ℝ} {M T : ℝ} (bound : ∀ x, |f x| ≤ M)
    (support : ∀ x, f x ≠ 0 → ‖x‖ ≤ T)
    (r : ℕ → ℝ) (pos : ∀ n, 0 < r n)
    (tiny : ∀ δ : ℝ, 0 < δ → ∃ n, (∫ x, osc (r n) f x) < δ) :
    ∀ᵐ x : ℂ, ContinuousAt f x := by
  let w (x : ℂ) := ⨅ n, osc (r n) f x
  have nn (n : ℕ) (x : ℂ) : 0 ≤ osc (r n) f x := osc_nonneg (pos n) bound x
  have lo (x : ℂ) : 0 ≤ w x := le_ciInf fun n => nn n x
  have hi (n : ℕ) (x : ℂ) : w x ≤ osc (r n) f x :=
    ciInf_le ⟨0, by rintro _ ⟨k,rfl⟩; exact nn k x⟩ n
  have iw : Integrable w := by
    have mw : Measurable w := Measurable.iInf (fun n => osc_measurable (pos n) bound)
    apply (supported_osc bound support (pos 0)).mono' mw.aestronglyMeasurable
    exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (lo x)]; exact hi 0 x
  have z : (∫ x, w x) = 0 := by
    refine le_antisymm ?_ (integral_nonneg lo)
    by_contra! p
    obtain ⟨n,hn⟩ := tiny _ p
    exact hn.not_ge (integral_mono iw (supported_osc bound support (pos n)) (hi n))
  have a : w =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg lo iw).mp z
  filter_upwards [a] with x hx
  change w x = 0 at hx
  apply Metric.continuousAt_iff.mpr
  intro ε e
  obtain ⟨n,hn⟩ := exists_lt_of_ciInf_lt (show (⨅ k, osc (r k) f x) < ε from hx.trans_lt e)
  refine ⟨r n,pos n,?_⟩
  intro y hy
  have mem : y ∈ ball x (r n) := hy
  have q := mem_ball_self (x:=x) (pos n)
  rw [Real.dist_eq]
  exact (abs_le.mpr ⟨by linarith only [gap bound q mem],gap bound mem q⟩).trans_lt hn

end RegularDissection.Frame.Central
