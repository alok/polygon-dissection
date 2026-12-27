import RegularDissection.BandHeight

/-! On a width divisible by m, m horizontal copies can change a constant
height by an arbitrary real amount. When the slope step projects to one,
the same fact holds between parallel sloping boundaries. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {D : Set XY} {v : XY} {a c d : ℝ}

theorem unit_height (m : ℕ) [NeZero m] (c d : ℝ) :
    Reach m axes 0 m (tilted 0 c) (tilted 0 d) := by
  have hn : north ∈ axes := by simp [axes]
  have he : east ∈ axes := by simp [axes]
  refine Up.ramps (Up.horizontal hn he (ramp_len ..) (ramp_len ..) ?_) hn
  intro p hp
  right
  refine ⟨-⌊p.2-c⌋,-⌊p.2-d⌋,?_⟩
  intro i hi
  rw [roof_ramp hi hp,roof_ramp hi hp]
  simp [slope]

theorem change_height (m : ℕ) [NeZero m] (c d : ℝ) (k : ℕ) :
    Reach m axes 0 (↑m * ↑k) (tilted 0 c) (tilted 0 d) := by
  induction k with
  | zero =>
    refine ⟨0,fun n _ => ⟨fun p hp => ?_,?_⟩⟩
    · have := hp.1.trans_lt hp.2
      simp at this
    have he : band 0 ((m:ℝ) * ↑(0:ℕ)) (tilted 0 c) (tilted 0 d) (↑m * ↑n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have := hp.1.1.trans_lt hp.1.2
      simp at this
    rw [he]; exact .empty
  | succ k ih =>
    have h := (unit_height m c d).shift (m*k)
    rw [add_zero,slide_tilt,slide_tilt,zero_mul,add_zero,add_zero] at h
    rw [Nat.cast_succ,mul_add,mul_one]
    exact ih.join h (by positivity) (by simp)

theorem Directions.offset (ha : Directions m D v a) (x c d : ℝ) (k : ℕ)
    (h : v.1 = 1 ∨ ∃ j : ℤ, d = c + m*j) :
    Reach m D x (x+↑m*↑k) (tilted a c) (tilted a d) := by
  rcases h with hv|⟨j,rfl⟩
  · have hh := ((change_height m (c-a*x) (d-a*x) k).shear
      ha.north_mem ha.slope_mem ha.pos ha.dir).shift x
    rw [mul_zero,add_zero,sloped_tilt_zero,sloped_tilt_zero,slide_tilt,slide_tilt,
      sub_add_cancel,sub_add_cancel,hv,one_mul] at hh
    exact hh
  exact vertical_change ha.north_mem _ _ _ _ _

end RegularDissection.Bands
