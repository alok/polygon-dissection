import RegularDissection.OscChoice28

open Finset
noncomputable section
namespace RegularDissection.Frame.Central

variable {ι : Type*} {D : Set ℂ} {I : Finset ι} {μ : ι → ℝ}

theorem perturb {h : ℂ → ℝ} {M U a : ℝ} {y z : ℂ}
    (b : ∀ x, |h x| ≤ U) (ha : |a| ≤ M) (hy : y ∈ D) (hz : z ∈ D) :
    (h y - h z) * a ≤ M * spread D h := by
  have l : |h y - h z| ≤ spread D h := abs_le.mpr
    ⟨by linarith [gap b hz hy],gap b hy hz⟩
  rw [mul_comm M]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul l ha (abs_nonneg _) ((abs_nonneg _).trans l))

/-- The coefficient of the source oscillation is one. Each output may
    select its own pair of witnesses, even for a common input plateau. -/
theorem split_spread (nd : D.Nonempty) (pos : ∀ i ∈ I, 0 ≤ μ i)
    {f F : ℂ → ℝ} {h : ι → ℂ → ℝ} {M U V : ℝ}
    (hn : ∀ i x, 0 ≤ h i x) (hb : ∀ i x, |h i x| ≤ U)
    (bf : ∀ x, |f x| ≤ V) (bF : ∀ x, |F x| ≤ M)
    (eq : ∀ x, ∑ i ∈ I, μ i * (h i x * F x) = f x) :
    ∑ i ∈ I, μ i * spread D (fun x => h i x * F x) ≤
      spread D f + 2*M * ∑ i ∈ I, μ i * spread D (h i) := by
  rcases I.eq_empty_or_nonempty with rfl | ne
  · simpa using spread_nonneg nd bf
  apply independent nd pos
  intro y z hy hz
  obtain ⟨u,_,maxu⟩ := I.exists_max_image (fun i => F (y i)) ne
  obtain ⟨v,_,minv⟩ := I.exists_min_image (fun i => F (z i)) ne
  refine le_trans ?_ (add_le_add_left (gap bf (hy u) (hz v)) _)
  rw [← eq (y u),← eq (z v),← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← mul_sub,mul_left_comm (2*M),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pos i hi)
  have a : h i (y i) * F (y i) ≤ h i (y i) * F (y u) :=
    mul_le_mul_of_nonneg_left (maxu i hi) (hn i _)
  have b : h i (z i) * F (z v) ≤ h i (z i) * F (z i) :=
    mul_le_mul_of_nonneg_left (minv i hi) (hn i _)
  linarith only [a,b,perturb (hb i) (bF (y u)) (hy i) (hy u),
    perturb (hb i) (bF (z v)) (hz v) (hz i)]

end RegularDissection.Frame.Central
