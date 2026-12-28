import RegularDissection.CenterNudge28
noncomputable section
namespace RegularDissection.Frame.Center
variable {I : Type*} {E : I → I → ℂ → Prop} {d err R T : ℝ} {i j : I} {x y : ℂ}

/-- Push a whole walk towards the centre, without commuting the moves
    assigned to different layers. Only vertices in the outer shell change. -/
theorem Fan.push (F : Fan E d err) (fit : Fits d err R) (p : Path E (R+d/4) i x j y)
    (hx : ‖x‖ ≤ R-d) (hy : ‖y‖ ≤ R-d) : Path E R i x j y := by
  choose t fixed cap near stay using F.nudge fit
  have side {i j : I} {x y : ℂ} (a : ‖x‖ ≤ R+d/4) (b : ‖y‖ ≤ R+d/4)
      (s : E i j (y-x)) :
      ‖y+t i x+t j y‖ ≤ R ∧ Path E R i (x+t i x) j (y+t i x+t j y) := by
    have n := F.bounded i j _ s
    have l := near i x a x (by simpa using F.pos.le) a
    have m := near i x a y n b
    have first : Path E R i (x+t i x) j (y+t i x) :=
      .go l m (by rwa [show y+t i x-(x+t i x)=y-x by abel])
    obtain ⟨r,last⟩ := stay j y (y+t i x) (by
      rw [add_sub_cancel_left]
      exact cap i x) m
    exact ⟨r,first.join last⟩
  have lower {i j : I} {x y : ℂ} (p : Path E (R+d/4) i x j y) :
      Path E R i (x+t i x) j (y+t j y) := by
    induction p with
    | @stay i x a => exact .stay (near i x a x (by simpa using F.pos.le) a)
    | @go i j x y a b s =>
      obtain ⟨r,first⟩ := side a b s
      have n := F.bounded i j _ s
      have l := near j y b x (by rwa [norm_sub_rev]) a
      have m := near j y b y (by simpa using F.pos.le) b
      obtain ⟨u,ret⟩ := stay i x (x+t j y) (by
        rw [add_sub_cancel_left]
        exact cap j y) l
      have middle : Path E R i (x+t j y+t i x) j (y+t i x+t j y) :=
        .go u r (by rwa [show y+t i x+t j y-(x+t j y+t i x)=y-x by abel])
      have last : Path E R i (x+t j y) j (y+t j y) :=
        .go l m (by rwa [show y+t j y-(x+t j y)=y-x by abel])
      exact ((first.join middle.rev).join ret.rev).join last
    | rev _ u => exact u.rev
    | join _ _ u v => exact u.join v
  simpa only [fixed i x hx,fixed j y hy,add_zero] using lower p

theorem Fan.confine (F : Fan E d err) (fit : Fits d err R) (p : Path E T i x j y)
    (hx : ‖x‖ ≤ R-d) (hy : ‖y‖ ≤ R-d) : Path E R i x j y := by
  have hd : 0 < d/4 := by linarith only [F.pos]
  obtain ⟨n,hn⟩ := exists_nat_gt ((T-R)/(d/4))
  have h := (div_lt_iff₀ hd).mp hn
  have reduce (k : ℕ) (q : Path E (R+k*(d/4)) i x j y) : Path E R i x j y := by
    induction k with
    | zero => simpa using q
    | succ k ih =>
      apply ih
      have le : R ≤ R+k*(d/4) := le_add_of_nonneg_right (mul_nonneg (by positivity) hd.le)
      apply F.push (fit.mono le) _ (by linarith) (by linarith)
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at q
      exact q
  exact reduce n (p.mono (by linarith only [h]))

end RegularDissection.Frame.Center
