import RegularDissection.CentralAxis28

open MeasureTheory Metric
open scoped Pointwise Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct

variable (G : Diagram)

/-- Half-width s/2 avoids a square root. Each facet is linear. -/
def body : Set ℂ := {x | ∀ j : ℤ,
  |(G.rot j x).re| ≤ G.s/2 ∧ |(G.rot j x).im| ≤ G.s/2}

theorem ball_in : closedBall 0 (G.s/2) ⊆ body G := by
  intro x hx j
  rw [mem_closedBall,dist_zero_right,← G.rot_norm j] at hx
  exact ⟨(Complex.abs_re_le_norm _).trans hx,(Complex.abs_im_le_norm _).trans hx⟩

theorem fits {x : ℂ} (hx : x ∈ body G) : ‖x‖ ≤ G.s := by
  rw [← G.rot_norm 0]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [(hx 0).1,(hx 0).2])

theorem body_compact : IsCompact (body G) := by
  have sub : body G ⊆ closedBall 0 G.s := fun x hx => by
    rw [mem_closedBall,dist_zero_right]; exact fits _ hx
  refine (isCompact_closedBall _ _).of_isClosed_subset ?_ sub
  unfold body
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro j
  simp only [Set.ofPred_and]
  exact (isClosed_le (by unfold Diagram.rot; fun_prop) continuous_const).inter
    (isClosed_le (by unfold Diagram.rot; fun_prop) continuous_const)

theorem body_symmetric (x) (hx : x ∈ body G) : -x ∈ body G := by
  intro j
  simpa only [Diagram.rot,mul_neg,Complex.neg_re,Complex.neg_im,abs_neg] using hx j

theorem body_rot (k : ℤ) (x) (hx : x ∈ body G) : G.rot k x ∈ body G := by
  intro j
  rw [← G.rot_shift]
  exact hx (j+k)

theorem body_convex : Convex ℝ (body G) := by
  intro x hx y hy a b ha hb h j
  have c : G.rot j (a • x + b • y) = a • G.rot j x + b • G.rot j y := by
    rw [G.rot_add]
    unfold Diagram.rot
    rw [mul_smul_comm,mul_smul_comm]
  have bound (r t : ℝ) (u : |r| ≤ G.s/2) (v : |t| ≤ G.s/2) :
      |a*r+b*t| ≤ G.s/2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left u ha) (mul_le_mul_of_nonneg_left v hb)).trans
      (by rw [← add_mul,h,one_mul])
  rw [c,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_re,
    Complex.smul_im,Complex.smul_im]
  exact ⟨bound _ _ (hx j).1 (hy j).1,bound _ _ (hx j).2 (hy j).2⟩

theorem body_area : 0 < volume.real (body G) :=
  (area_pos (half_pos G.hs)).trans_le (measureReal_mono (ball_in G)
    (body_compact G).measure_lt_top.ne)

end RegularDissection.Frame.Central
