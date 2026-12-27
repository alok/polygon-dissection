import RegularDissection.Boundary

/-! Add the parity correction to the exact boundary cover.
The boundary cover need not be a matching in the interior. -/
noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] {D : Steps a b}
  {d s : ℝ} {E F U : Set Plane}

/-- The only restriction on counts inside U is implicit in the support. -/
structure Collar (D : Steps a b) (s : ℝ) (U E : Set Plane) : Prop where
  rule : PlaneRule (· ∈ E)
  source : E ⊆ enlarged (a*b) s
  target : E ⊆ D.G ⁻¹' enlarged (a*b) s
  exact_outside : ∀ᶠ x in residual Plane,
    x ∉ U → D.count E x = mark (enlarged (a*b) s) x

theorem support_ends (h : ∀ x ∈ F, deep (a*b) s d x ∧ deep (a*b) s d (D.G x))
    {x : Plane} (hx : ¬deep (a*b) s d x) (t : Label a) : D.slot t x ∉ F := by
  intro ht
  apply hx
  apply deep.from_branch t.2
  unfold slot at ht
  split at ht
  · exact (h _ ht).1
  have he := (h _ ht).2
  rwa [IsometryEquiv.trans_apply,IsometryEquiv.apply_symm_apply] at he

theorem Collar.combine (h : D.Collar s U E) (hd : 0 ≤ d)
    (hu : ∀ x ∈ U, deep (a*b) s d x)
    (hb : D.Boundary s d (ink (enlarged (a*b) s) + D.parity E)) :
    ∃ P, D.Initial s d P := by
  obtain ⟨F,hf,ht,hb⟩ := hb
  let P := {x | ¬(x ∈ E ↔ x ∈ F)}
  refine ⟨P,h.rule.toggle hf,?_⟩
  filter_upwards [h.exact_outside,hb] with x hx hf'
  by_cases he : deep (a*b) s d x
  · refine Or.inr ⟨?_,he⟩
    have hp : (D.count P x : ZMod 2) = 1 := by
      change D.parity {x | ¬(x ∈ E ↔ x ∈ F)} _ = _
      rw [parity_toggle,Pi.add_apply,hf',Pi.add_apply,add_left_comm,
        CharTwo.add_self_eq_zero,add_zero]
      simp [ink,he.mem hd]
    have he' := congrArg ZMod.val hp
    rw [ZMod.val_natCast,ZMod.val_one] at he'
    exact Nat.odd_iff.mpr he'
  refine Or.inl (Eq.trans ?_ (hx (fun h => he (hu x h))))
  rw [count,count]
  congr 1
  ext i
  simp [P,support_ends ht he i]

end RegularDissection.Blocks.Steps
