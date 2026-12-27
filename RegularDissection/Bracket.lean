import RegularDissection.Phase

/-! In units π/(ab), choose adjacent angles on opposite sides of the
inward normal. Each of the two columns contributes exactly one of them. -/
namespace RegularDissection.Blocks.Phase
variable {a b : ℕ} (p : Phase a b)

structure Pair (j : Fin b) (d e : ℤ) : Prop where
  left : -(b:ℤ) ≤ d ∧ d < 0
  right : 0 ≤ e ∧ e ≤ b
  length : e-d < 2*b
  columns : (d ≡ p.first j [ZMOD 2*b] ∧ e ≡ p.second j [ZMOD 2*b]) ∨
    (d ≡ p.second j [ZMOD 2*b] ∧ e ≡ p.first j [ZMOD 2*b])

theorem away (j : Fin b) (h : p.g = (b:ℤ)-1) : p.first j % (2*b) ≠ 0 := by
  rcases p.places with ⟨hg,_⟩|⟨_,hn⟩
  · omega
  intro he
  have h₁ : p.first j ≡ 0 [ZMOD 2*b] := (Int.mod_modEq _ _).symm.trans (by rw [he])
  obtain ⟨k,hk⟩ := Int.modEq_zero_iff_dvd.mp (h₁.add hn)
  unfold first at hk
  rw [mul_assoc] at hk
  omega

theorem bracket (j : Fin b) : ∃ d e, p.Pair j d e := by
  let m := p.first j % (2*b)
  have hb := p.layers
  have hg := p.bounds
  have h₀ : 0 ≤ m := Int.emod_nonneg _ (by omega)
  have h₁ : m < 2*b := Int.emod_lt_of_pos _ (by omega)
  have h₂ : p.g = (b:ℤ)-1 → m ≠ 0 := p.away j
  have hm : m ≡ p.first j [ZMOD 2*b] := Int.mod_modEq _ _
  have hf : m-2*b ≡ p.first j [ZMOD 2*b] := by
    exact (Int.modEq_iff_add_fac.mpr ⟨1,by ring⟩ : m-2*b ≡ m [ZMOD 2*b]).trans hm
  have hs : m+p.g-2*b ≡ p.second j [ZMOD 2*b] := by
    have h := (hf.add_right p.g).trans (p.diff j).symm
    rw [show m+p.g-2*b = m-2*b+p.g by ring]
    exact h
  by_cases hl : m+p.g < 2*b
  · exact ⟨m+p.g-2*b,m,⟨by omega,by omega⟩,⟨h₀,by omega⟩,by omega,.inr ⟨hs,hm⟩⟩
  exact ⟨m-2*b,m+p.g-2*b,⟨by omega,by omega⟩,⟨by omega,by omega⟩,by omega,.inl ⟨hf,hs⟩⟩

theorem chosen (j : Fin b) :
    ∃ d e, p.Pair j d e ∧ (j = p.l → -(a:ℤ)*b < 2*d ∧ 2*e < (a:ℤ)*b) := by
  have hb := p.layers
  have ha := p.rows
  by_cases h : a = 2 ∧ j = p.l
  · obtain ⟨rfl,rfl⟩ := h
    have hg : p.g = (b:ℤ)-1 := by
      rcases p.places with ⟨_,h⟩|⟨h,_⟩
      · norm_num at h
        have h' : (b:ℤ) ≡ 0 [ZMOD 2*b] := h.symm.trans Int.modulus_modEq_zero
        have := Int.le_of_dvd (show 0 < (b:ℤ) by omega) (Int.modEq_zero_iff_dvd.mp h')
        omega
      exact h
    have h₁ : -1 ≡ p.first p.l [ZMOD 2*b] := by
      apply Int.modEq_iff_add_fac.mpr
      refine ⟨-1,?_⟩
      unfold first; push_cast; ring
    have h₂ := (h₁.add_right p.g).trans (p.diff p.l).symm
    rw [hg] at h₂
    refine ⟨-1,-1+((b:ℤ)-1),⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,by omega,
      .inl ⟨h₁,h₂⟩⟩,?_⟩
    intro _; push_cast; constructor <;> omega
  obtain ⟨d,e,hp⟩ := p.bracket j
  refine ⟨d,e,hp,fun he => ?_⟩
  have hm : 3 ≤ (a:ℤ) := by omega
  have h' := mul_le_mul_of_nonneg_right hm (show 0 ≤ (b:ℤ) by omega)
  rw [neg_mul]
  have := hp.left
  have := hp.right
  constructor <;> omega

end RegularDissection.Blocks.Phase
