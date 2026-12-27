import RegularDissection.BandSlopeValue

/-! Raising a sloping line through a complete set of residues. -/
noncomputable section
open Set
namespace RegularDissection.Bands.System
variable {m : ℕ} [NeZero m] (R : System m)

theorem atom_period (i : ℕ) {S : Set XY} (hs : Shape S) (hu : S ⊆ unit) (z : ℤ) :
    R.value i (Glyph.atom S hs hu (z+m)) = R.value i (Glyph.atom S hs hu z) := by
  apply R.value_mod
  intro p
  rw [Glyph.atom_val,Glyph.atom_val]
  split
  · exact Int.add_modEq_right
  rfl

theorem vertical_sum (a c : ℝ) (i : ℕ) :
    (∑ k : Fin m, R.value i (incline a (c+k.val) i)) =
      ∑ k : Fin m, R.value i (Glyph.atom unit unit_shape (Subset.refl _) k) := by
  let F := fun S : Set XY => ∑ k : Fin m, R.value i (localize (incline a (c+k.val) i) S)
  let G := fun S : Set XY =>
    ∑ k : Fin m, R.value i (localize (Glyph.atom unit unit_shape (Subset.refl _) k) S)
  have h : F unit = G unit := by
    apply (Cut.glyph (incline a c i) unit_shape).elim (Q := fun S => F S = G S)
    · simp [F,G]
    · intro U V _ hU hV hd h₁ h₂
      have he (g : Glyph) : R.value i (localize g (U ∪ V)) =
          R.value i (localize g U) + R.value i (localize g V) :=
        R.embed_injective (R.slot_split (localize_union g hU hV hd) i)
      simp only [F,G,he,Finset.sum_add_distrib]
      exact congrArg₂ (·+·) h₁ h₂
    rintro S hu hs ⟨j,hj⟩
    have he (k : Fin m) : localize (incline a (c+k.val) i) S =
        Glyph.atom S hs hu (j+k.val) :=
      localize_atom hs hu fun p hp => (incline_raise a c i k (hu hp)).trans
        (congrArg (fun x : ℤ => x + k.val) (hj p hp))
    have he' (k : Fin m) : localize (Glyph.atom unit unit_shape (Subset.refl _) k) S =
        Glyph.atom S hs hu k := localize_atom hs hu fun p hp => by rw [Glyph.atom_val,ite_eq_left (hu hp)]
    simp only [F,G,he,he']
    exact cycle_int (fun z => R.value i (Glyph.atom S hs hu z)) (R.atom_period i hs hu) j
  simpa only [F,G,localize_unit] using h

theorem average (a c : ℝ) : (∑ k : Fin m, R.totalSlope a (c+k.val)) = 0 := by
  unfold totalSlope
  rw [Finset.sum_comm]
  simp_rw [R.vertical_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  simpa using R.constant_sum 0 (Glyph.atom unit unit_shape (Subset.refl _) k.val)

theorem vanish {a : ℝ} (h : ∀ c d, m • R.totalSlope a c = m • R.totalSlope a d) (c : ℝ) :
    (m*m) • R.totalSlope a c = 0 := by
  have he : (∑ _k : Fin m, m • R.totalSlope a c) =
      ∑ k : Fin m, m • R.totalSlope a (c+k.val) := Finset.sum_congr rfl fun _ _ => h _ _
  conv at he => rhs; rw [← Finset.smul_sum,R.average,smul_zero]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_smul] using he

end RegularDissection.Bands.System
