import RegularDissection.StrictArc28

noncomputable section
namespace RegularDissection.Frame.Center

/-- A displacement depends only on the layers and not the starting point.
    An edge may always be traversed in the reverse direction. -/
inductive Path {I : Type*} (E : I → I → ℂ → Prop) (R : ℝ) : I → ℂ → I → ℂ → Prop
  | stay {i x} (hx : ‖x‖ ≤ R) : Path E R i x i x
  | go {i j x y} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (h : E i j (y-x)) :
      Path E R i x j y
  | rev {i j x y} (p : Path E R i x j y) : Path E R j y i x
  | join {i j k x y z} (p : Path E R i x j y) (q : Path E R j y k z) : Path E R i x k z

variable {I : Type*} {E : I → I → ℂ → Prop} {d R T : ℝ} {i j : I} {x y : ℂ}

structure Fan (E : I → I → ℂ → Prop) (d b : ℝ) : Prop where
  pos : 0 < d
  bounded : ∀ i j v, E i j v → ‖v‖ ≤ d
  round : ∀ i, ∃ j, ∀ a : ℂ, ‖a‖ = d → ∃ w, E i j w ∧ ‖w-a‖ ≤ b

theorem Path.mono (p : Path E R i x j y) (h : R ≤ T) : Path E T i x j y := by
  induction p with
  | stay a => exact .stay (a.trans h)
  | go a b s => exact .go (a.trans h) (b.trans h) s
  | rev _ u => exact u.rev
  | join _ _ u v => exact u.join v

/-- The error b is absolute. Both regimes use the same proof. -/
def Fits (d b R : ℝ) := (4*b ≤ d ∧ 3*d ≤ R) ∨ (2*b ≤ d ∧ 17*d ≤ 4*R)
variable {b : ℝ}

theorem Fits.mono (fit : Fits d b R) (le : R ≤ T) : Fits d b T := by
  rcases fit with ⟨a,h⟩|⟨a,h⟩
  · exact .inl ⟨a,h.trans le⟩
  exact .inr ⟨a,by linarith⟩

theorem Fits.loss (fit : Fits d b R) (pos : 0 < d) {l : ℝ}
    (lp : 0 ≤ l) (xlo : l*(R+d/4) ≥ d) :
    b ≤ l*(R-2*d) ∧ b+d/4 ≤ l*(R-3*d/4) := by
  rcases fit with ⟨a,h⟩|⟨a,h⟩
  · constructor <;> linarith only [a,xlo,mul_le_mul_of_nonneg_left h lp,
      mul_nonneg lp pos.le]
  constructor <;> linarith only [a,xlo,mul_le_mul_of_nonneg_left h lp,
    mul_nonneg lp pos.le]

/-- One or two inward displacements. We only need to stay in the disk,
    even when one of the individual steps increases the norm. -/
theorem projected {x y w : ℂ} {l B D : ℝ} (lp : 0 ≤ l) (l1 : l ≤ 1)
    (near : ‖w+l • x‖ ≤ B) (hy : ‖y‖ ≤ T) (hd : ‖y-x‖ ≤ D) :
    ‖y+w‖ ≤ T-l*(T-D)+B := by
  have rel : y+w=(1-l) • y+l • (y-x)+(w+l • x) := by
    rw [sub_smul,one_smul,smul_sub]
    abel
  rw [rel]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) near)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg lp,
    abs_of_nonneg (sub_nonneg.mpr l1)]
  linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr l1),
    mul_le_mul_of_nonneg_left hd lp]

end RegularDissection.Frame.Center
