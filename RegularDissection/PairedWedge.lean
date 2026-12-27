import RegularDissection.FourCells

/-! A basic triangle contributes only pairs of translated cells. -/
noncomputable section
open Set Pentagon Filter
open OddFour (bit vertex)
open scoped Classical
namespace RegularDissection.Blocks.Wedge
open Steps
variable {n N L k : ℕ} {s : ℝ}

private theorem split_cell {x y : ℝ} (hs : 0 < s) (he : x+y ≠ s) :
    bit (s/2 ≤ x ∧ 0 ≤ y ∧ x+y < s) + bit (0 ≤ x ∧ s/2 ≤ y ∧ x+y < s) +
      (bit (0 ≤ x ∧ x < s/4 ∧ 0 ≤ y ∧ y < s/2) +
       bit (s/4 ≤ x ∧ x < s/2 ∧ 0 ≤ y ∧ y < s/2)) =
    bit (0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ s) := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · rcases lt_or_gt_of_ne he with h|h
      · rcases le_or_gt (s/2) x with h₁|h₁
        · simp [hx,hy,h,h.le,h₁,not_lt.mpr h₁,show ¬ x < s/4 by linarith,
            show ¬ s/2 ≤ y by linarith]
        rcases le_or_gt (s/2) y with h₂|h₂
        · simp [hx,hy,h,h.le,h₁.not_ge,h₂,not_lt.mpr h₂]
        rcases le_or_gt (s/4) x with h₃|h₃
        · simp [hx,hy,h,h.le,h₁,h₁.not_ge,h₂,h₂.not_ge,h₃,h₃.not_gt]
        simp [hx,hy,h,h.le,h₁.not_ge,h₂,h₂.not_ge,h₃,h₃.not_ge]
      by_cases h₂ : y < s/2
      · simp [h.not_ge,h.asymm,show ¬x < s/4 by linarith,show ¬x < s/2 by linarith]
      simp [h.not_ge,h.asymm,h₂]
    simp [hy,show ¬s/2 ≤ y by linarith]
  simp [hx,show ¬s/2 ≤ x by linarith,show ¬s/4 ≤ x by linarith]

variable [NeZero n]

theorem paired (hn : 3 ≤ n) (hs : 0 < s) (he : s = 4*(L:ℝ)*N*k) :
    Paired n N L k (enlarged n s) (ink (K n s)) := by
  have h₁ : Paired n N L k (enlarged n s) (ink (cap n s) + ink (otherCap n s)) := by
    rw [← cap_image hn he]
    refine .step _ _ _ (cap_rule _ _) ?_ ?_
    · rintro x ⟨h₁,h₂,h₃⟩
      exact K_subset hn hs ((mem x).mpr ⟨by linarith,h₂,h₃.le⟩)
    rw [← image_subset_iff, cap_image hn he]
    rintro x ⟨h₁,h₂,h₃⟩
    exact K_subset hn hs ((mem x).mpr ⟨h₁,by linarith,h₃.le⟩)
  have h₂ : Paired n N L k (enlarged n s) (ink (left n s) + ink (rightCell n s)) := by
    rw [← left_image hn he]
    refine .step _ _ _ (left_rule _ _) ?_ ?_
    · rintro x ⟨h₁,h₂,h₃,h₄⟩
      exact K_subset hn hs ⟨h₁,h₃,by linarith⟩
    rw [← image_subset_iff, left_image hn he]
    rintro x ⟨h₁,h₂,h₃,h₄⟩
    exact K_subset hn hs ⟨by linarith,h₃,by linarith⟩
  apply (h₁.add h₂).congr
  have ha : ∀ᶠ x in residual Plane, radial n x ≠ s := by
    apply (radial_affine n).avoid
    refine ⟨0,vertex n 0,?_⟩
    rw [(vertex_zero hn).1]
    simp [radial]
  filter_upwards [ha] with x hx
  simpa only [ink,cap,otherCap,left,rightCell,K,mem_ofPred_eq,Pi.add_apply,uv] using
    split_cell (x := u n x) (y := v n x) hs (by rwa [uv])

end RegularDissection.Blocks.Wedge
