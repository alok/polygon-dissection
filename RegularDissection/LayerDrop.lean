import RegularDissection.RimStrips

/-! Add a small multiple of the distance to a strictly inward layer.
Every arrow then decreases a single real function by a fixed amount. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Blocks.Steps.Picks.Lines
open Wedge
variable {a b : ℕ} [NeZero a] [NeZero b] {D : Steps a b} {p : Picks D} (q : p.Lines)

def score (r j : Fin b) : ℝ := (r-j).val

omit [NeZero b] in
theorem score_bounds (r j : Fin b) : 0 ≤ score r j ∧ score r j < b :=
  ⟨by unfold score; positivity,by unfold score; exact_mod_cast (r-j).isLt⟩

theorem score_step {r j : Fin b} (h : j ≠ r) : score r (j+1) + 1 = score r j := by
  have he : r-j ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hp : (r-j).val ≠ 0 := fun hz => he (Fin.ext hz)
  have h' : (r-(j+1)).val + 1 = (r-j).val := by
    rw [← sub_sub,Fin.val_sub_one_of_ne_zero he]
    omega
  unfold score
  exact_mod_cast h'

theorem descent (s l : ℝ) : ∃ φ r t ε, (q.arrows s l).Descent φ r t ε := by
  obtain ⟨r,h₁,h₂⟩ := p.strict
  let m := min (-radial (a*b) q.w) (min (-radial (a*b) (p.L r)) (-radial (a*b) (p.R r)))
  have hm : 0 < m := lt_min (neg_pos.mpr q.fall) (lt_min (neg_pos.mpr h₁) (neg_pos.mpr h₂))
  let ε := m / ((b:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε*((b:ℝ)+1) = m := div_mul_cancel₀ _ (by positivity)
  let φ (i : Fin b) (x : Plane) := radial (a*b) x + ε * score r i
  have upper (i : Fin b) : ε * score r i < ε*b :=
    mul_lt_mul_of_pos_left (score_bounds r i).2 he
  have lower (i : Fin b) : 0 ≤ ε * score r i :=
    mul_nonneg he.le (score_bounds r i).1
  have heavy (i j : Fin b) (x z : Plane) (hz : m ≤ -radial (a*b) z) :
      φ j (x+z) + ε ≤ φ i x := by
    unfold φ
    rw [radial_add]
    linarith [upper j,lower i]
  have forward (i : Fin b) (x z : Plane) (hz : radial (a*b) z ≤ 0)
      (hr : i = r → m ≤ -radial (a*b) z) : φ (i+1) (x+z) + ε ≤ φ i x := by
    by_cases hi : i = r
    · exact heavy _ _ _ _ (hr hi)
    unfold φ
    rw [radial_add]
    linarith [congrArg (ε*·) (score_step hi)]
  refine ⟨φ,s-l,s+ε*b,ε,he,?_,?_,?_⟩
  · intro i x hx
    exact hx.2.1.le.trans (le_add_of_nonneg_right (lower _))
  · intro i x hx
    exact add_lt_add_of_le_of_lt ((mem x).mp hx.1).2.2 (upper _)
  intro i x _
  rcases i with _|⟨j,_|_⟩
  · exact heavy q.e (q.e-1) x q.w (min_le_left _ _)
  · exact forward j x (p.L j) (p.fallL j) (by rintro rfl; exact (min_le_right _ _).trans (min_le_left _ _))
  exact forward j x (p.R j) (p.fallR j) (by rintro rfl; exact (min_le_right _ _).trans (min_le_right _ _))

end RegularDissection.Blocks.Steps.Picks.Lines
