import RegularDissection.PhaseCell28

noncomputable section
namespace RegularDissection.Frame.Phase28

/-- X r k is the actual vertex after r principal moves and k corrections
    of that batch. Zero-length batches are allowed, including at r = 0. -/
structure Road where
  g : Basis
  origin : ℂ
  w : ℕ → ℂ
  X : Cell → ℕ → ℕ → ℂ
  count : Cell → ℕ → ℕ
  flip : Cell → ℕ → Bool → Bool
  start : ∀ p, X p 0 0 = origin + g.point p
  main : ∀ p r, X p (r+1) 0 = X p r (count p r) + w r
  step : ∀ p r j, j < count p r →
    X p r (j+1)-X p r j = oriented g.A (flip p r false) ∨
    X p r (j+1)-X p r j = oriented g.B (flip p r true)

namespace Road
variable (T : Road)

/-- Only the initial representative needs to be in the half-open cell.
    All previous integral corrections disappear in this calculation. -/
theorem back (p : Cell) (r : ℕ) : ∀ j ≤ T.count p r,
    Residue T.g (T.X p r j - T.origin - travel28 T.w r) p := by
  induction r with
  | zero =>
    intro j hj
    induction j with
    | zero => simpa [T.start,travel28] using initial T.g p
    | succ j ih =>
      apply (ih (by omega)).axis (ra:=T.flip p 0 false) (rb:=T.flip p 0 true)
      rw [show T.X p 0 (j+1)-T.origin-travel28 T.w 0-(T.X p 0 j-T.origin-travel28 T.w 0)
        = T.X p 0 (j+1)-T.X p 0 j by ring]
      exact T.step p 0 j hj
  | succ r ih =>
    intro j hj
    induction j with
    | zero =>
      rw [T.main,travel_next28,show T.X p r (T.count p r)+T.w r-T.origin-(travel28 T.w r+T.w r)
        = T.X p r (T.count p r)-T.origin-travel28 T.w r by ring]
      exact ih _ le_rfl
    | succ j hj' =>
      apply (hj' (by omega)).axis (ra:=T.flip p (r+1) false) (rb:=T.flip p (r+1) true)
      rw [show T.X p (r+1) (j+1)-T.origin-travel28 T.w (r+1)-
        (T.X p (r+1) j-T.origin-travel28 T.w (r+1))
        = T.X p (r+1) (j+1)-T.X p (r+1) j by ring]
      exact T.step p (r+1) j hj

theorem once (p : Cell) (r : ℕ) {j k : ℕ}
    (hj : j ≤ T.count p r) (hk : k ≤ T.count p r) (he : T.X p r j = T.X p r k) : j=k := by
  have hd : (-(oriented T.g.A (T.flip p r false))).re *
        (-(oriented T.g.B (T.flip p r true))).im -
        (-(oriented T.g.A (T.flip p r false))).im *
        (-(oriented T.g.B (T.flip p r true))).re ≠ 0 := by
    have h := T.g.det
    unfold oriented
    split_ifs <;> simp only [neg_neg,Complex.neg_re,Complex.neg_im] <;>
      intro h0 <;> apply h <;> linarith
  exact fold_injective28 hd (fun i hi => by simpa only [neg_neg] using T.step p r i hi) hj hk he

def ReadMain (r : ℕ) (arrive : Bool) (y : ℂ) (p : Cell) (j : ℕ) : Prop :=
  j=0 ∧ y = if arrive then T.X p (r+1) 0 else T.X p r (T.count p r)

def ReadFold (r : ℕ) (axis last : Bool) (y : ℂ) (p : Cell) (j : ℕ) : Prop :=
  j < T.count p r ∧ y = T.X p r (j + if last = T.flip p r axis then 0 else 1)

theorem principal {p q : Cell} {r j k : ℕ} {arrive : Bool} {y : ℂ}
    (a : T.ReadMain r arrive y p j) (b : T.ReadMain r arrive y q k) :
    p=q ∧ j=k := by
  refine ⟨?_,a.1.trans b.1.symm⟩
  have h := a.2.symm.trans b.2
  cases arrive
  · change T.X p r (T.count p r) = T.X q r (T.count q r) at h
    have hd := T.back p r _ le_rfl
    rw [h] at hd
    exact hd.unique (T.back q r _ le_rfl)
  · change T.X p (r+1) 0 = T.X q (r+1) 0 at h
    have hd := T.back p (r+1) 0 (Nat.zero_le _)
    rw [h] at hd
    exact hd.unique (T.back q (r+1) 0 (Nat.zero_le _))

theorem correction {p q : Cell} {r j k : ℕ} {axis last : Bool} {y : ℂ}
    (a : T.ReadFold r axis last y p j) (b : T.ReadFold r axis last y q k) :
    p=q ∧ j=k := by
  have h := a.2.symm.trans b.2
  have hj : j + (if last = T.flip p r axis then 0 else 1) ≤ T.count p r := by
    have := a.1
    split <;> omega
  have hk : k + (if last = T.flip q r axis then 0 else 1) ≤ T.count q r := by
    have := b.1
    split <;> omega
  have ha := T.back p r _ hj
  rw [h] at ha
  have hp := ha.unique (T.back q r _ hk)
  subst q
  exact ⟨rfl,Nat.add_right_cancel (T.once p r hj hk h)⟩

end Road
end RegularDissection.Frame.Phase28
