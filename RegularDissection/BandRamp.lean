import RegularDissection.BandAverage

/-! A fixed block of width m cubed works for both orientations. -/
noncomputable section
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {v : XY} {a : ℝ}

def ramp (a c : ℝ) (w : ℕ) := List.ofFn (fun i : Fin w => incline a c i)
def level (w : ℕ) := List.replicate w (0 : Glyph)
def span (m : ℕ) := m*(m*m)

@[simp] theorem ramp_len (a c : ℝ) (w : ℕ) : (ramp a c w).length = w := List.length_ofFn
@[simp] theorem level_len (w : ℕ) : (level w).length = w := List.length_replicate

structure Ramp (R : System m) (v : XY) (a : ℝ) : Prop where
  moves : R.accepts v
  pos : 0 < v.1
  dir : a*v.1 + v.2 = 0
  unit : v.1 = 1 ∨ a = 1

namespace System
variable (R : System m)

theorem slope_period (h : Ramp R v a) (c : ℝ) :
    R.totalSlope a (c-a*m) = R.totalSlope a c := by
  rcases h.unit with hx|rfl
  · exact R.unit_run h.moves hx h.dir _ _
  apply Finset.sum_congr rfl
  intro i _
  apply R.value_mod
  intro p
  by_cases hp : p ∈ unit
  · rw [incline_at _ _ _ hp,incline_at _ _ _ hp]
    have he : slope 1 (c-1*m) i p = slope 1 c i p + m := by unfold slope; ring
    rw [he,Int.floor_add_natCast,Int.neg_modEq_neg]
    exact Int.add_modEq_right
  rw [Glyph.out _ p hp,Glyph.out _ p hp]

theorem slope_zero (h : Ramp R v a) (c : ℝ) :
    (m*m) • R.totalSlope a c = 0 := by
  apply R.vanish
  rcases h.unit with hx|rfl
  · exact fun c d => congrArg (m • ·) (R.unit_run h.moves hx h.dir c d)
  exact R.unit_slope h.moves h.pos h.dir

theorem step_m (i : ℕ) (g : Glyph) : R.value (m+i) g = R.value i g := by
  rw [Nat.add_comm,R.value_period]

theorem slope_blocks (h : Ramp R v a) (c : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (m*k), R.value i (incline a c i)) = k • R.totalSlope a c := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,Finset.sum_range_add]
    have he (i : ℕ) : R.value (m+i) (incline a c (m+i)) =
        R.value i (incline a (c-a*m) i) := by
      rw [R.step_m,Nat.add_comm m,incline_translate]
    simp_rw [he]
    rw [ih,R.slope_period h,succ_nsmul',totalSlope,Fin.sum_univ_eq_sum_range
      (fun i => R.value i (incline a c i))]

theorem ramp_eq (h : Ramp R v a) (c : ℝ) :
    R.read (level (span m)) = R.read (ramp a c (span m)) := by
  rw [level,← List.ofFn_const]
  apply R.recover_sum
  simp only [value_zero,Finset.sum_const_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i => R.value i (incline a c i)),span,
    R.slope_blocks h,R.slope_zero h]

theorem padded (h : Ramp R v a) (c : ℝ) :
    ∃ k : ℕ, R.act (level (m*k) ++ level (span m)) (level (m*k) ++ ramp a c (span m)) ∧
      R.act (level (span m) ++ level (m*k)) (ramp a c (span m) ++ level (m*k)) :=
  R.recover (R.ramp_eq h c) (by simp)

end System
end RegularDissection.Bands
