import RegularDissection.PhaseFinal28

noncomputable section
namespace RegularDissection.Frame.Phase28

/-- Physical angle at one source and one edge label. The direction of
    the grid axis is encoded by b. The intrinsic end is encoded by t. -/
def bearing (b t : Bool) (θ β : ℝ) : ℝ :=
  (if t then -θ else θ) + (if b then β else -β)

/-- An interval covering all allowed parameters, at one fixed reading
    of the physical angle. Its centre need not be estimated separately. -/
def sector (lo hi β₀ β₁ ε : ℝ) (b t : Bool) (φ : ℝ) : Prop :=
  (if t then -hi else lo) + (if b then β₀ else -β₁) - ε ≤ φ ∧
  φ ≤ (if t then -lo else hi) + (if b then β₁ else -β₀) + ε

variable {lo hi β₀ β₁ ε φ θ β : ℝ} {b t b' t' : Bool}

theorem to_sector (ht : lo ≤ θ ∧ θ ≤ hi) (hb : β₀ ≤ β ∧ β ≤ β₁)
    (h : |φ-bearing b t θ β| ≤ ε) : sector lo hi β₀ β₁ ε b t φ := by
  rw [abs_le] at h
  cases b <;> cases t <;> simp [bearing,sector] at h ⊢ <;> constructor <;> linarith

theorem same_axis (hs : β₁+ε < lo) (hg : hi-lo+2*ε < 2*β₀)
    (h : sector lo hi β₀ β₁ ε b t φ) (h' : sector lo hi β₀ β₁ ε b' t' φ) :
    b=b' ∧ t=t' := by
  cases b <;> cases b' <;> cases t <;> cases t' <;>
    simp [sector] at h h' ⊢ <;> linarith

/-- In the two-ring ranges the four closed arcs are disjoint. -/
theorem ring_axis (h : sector 0.36 0.78 0.227 0.229 0.016 b t φ)
    (h' : sector 0.36 0.78 0.227 0.229 0.016 b' t' φ) :
    b=b' ∧ t=t' := same_axis (by norm_num) (by norm_num) h h'

/-- For the narrower angular separation of the one-ring ranges
    the estimate 0.016 is not enough by itself. -/
theorem overlap :
    |(0.57:ℝ)-bearing true false 0.45 0.125| ≤ 0.005 ∧
    |(0.57:ℝ)-bearing false false 0.69 0.125| ≤ 0.005 := by
  norm_num [bearing]

end RegularDissection.Frame.Phase28
