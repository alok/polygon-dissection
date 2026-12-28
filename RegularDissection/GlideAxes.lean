import RegularDissection.GlideCrossing

/-! A change of projection affects oriented crossing counts by one
difference of endpoint values. It therefore disappears on a closed path. -/
noncomputable section
namespace RegularDissection.Glide

def agree (x y : ℝ) : ℤ := if flag x = flag y then 1 else 0
def tally (x u d : ℝ) : ℤ := if flag x = flag u then 0 else sign d

private theorem signs_pos {d t : ℝ} (h : 0 < d*t) : sign t = sign d := by
  rcases mul_pos_iff.mp h with ⟨a,b⟩|⟨a,b⟩
  · simp [sign,a,b]
  · simp [sign,a,b,not_lt.mpr a.le,not_lt.mpr b.le]

private theorem signs_neg {d t : ℝ} (h : d*t < 0) : sign t = -sign d := by
  have h' := signs_pos (d := -d) (t := t) (by rwa [neg_mul,neg_pos])
  rwa [sign_neg] at h'

set_option maxHeartbeats 600000 in
theorem contrast {x y u v d t : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : x*v - y*u = d*t) :
    tally x u t - tally y v t = sign d * (agree x y - agree u v) := by
  rcases hx.lt_or_gt with a|a <;> rcases hy.lt_or_gt with b|b <;>
    rcases hu.lt_or_gt with c|c <;> rcases hv.lt_or_gt with e|e
  all_goals
    simp only [tally,agree,flag]
    first
    | grind
    | have hs : 0 < d*t := by rw [← h]; nlinarith
      have := signs_pos hs
      grind
    | have hs : d*t < 0 := by rw [← h]; nlinarith
      have := signs_neg hs
      grind

end RegularDissection.Glide
