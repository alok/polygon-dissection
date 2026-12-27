import RegularDissection.Bracket

/-! The directions are centrally symmetric. Equal normal components can
occur in only one layer. -/
namespace RegularDissection.Blocks.Phase
variable {a b : ℕ} {j k : Fin b} {d e d' e' : ℤ} (p : Phase a b)

def Allowed (j : Fin b) (d : ℤ) :=
  d ≡ p.first j [ZMOD 2*b] ∨ d ≡ p.second j [ZMOD 2*b]

variable {p}
theorem Allowed.opposite (h : p.Allowed j d) : p.Allowed j (d + (a:ℤ)*b) := by
  rcases p.places with ⟨hg,hn⟩|⟨_,hn⟩
  · have he := p.diff j
    rw [hg] at he
    rcases h with h|h
    · exact .inr ((h.add hn).trans he.symm)
    refine .inl (((h.trans he).add hn).trans ?_)
    exact Int.modEq_iff_add_fac.mpr ⟨-1,by ring⟩
  rcases h with h|h
  · exact .inl (by simpa only [add_zero] using h.add hn)
  exact .inr (by simpa only [add_zero] using h.add hn)

theorem Pair.both (h : p.Pair j d e) : p.Allowed j d ∧ p.Allowed j e := by
  rcases h.columns with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨.inl h₁,.inr h₂⟩
  exact ⟨.inr h₁,.inl h₂⟩

theorem Pair.sum (h : p.Pair j d e) :
    d+e ≡ -((a:ℤ)*b)-4-4*j.val [ZMOD 2*b] := by
  rw [show -((a:ℤ)*b)-4-4*j.val = p.first j + p.second j by unfold first second; ring]
  rcases h.columns with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact h₁.add h₂
  rw [add_comm d]
  exact h₂.add h₁

theorem Pair.unique (h : p.Pair j d e) (h' : p.Pair k d' e')
    (he : d+e = 0) (he' : d'+e' = 0) : j = k := by
  have hz := h.sum.symm.trans ((show d+e ≡ d'+e' [ZMOD 2*b] by rw [he,he']).trans h'.sum)
  obtain ⟨m,hm⟩ := Int.modEq_iff_add_fac.mp hz
  have ht : 2*((j.val:ℤ)-k.val) = b*m := by linarith
  obtain ⟨r,hr⟩ := p.odd
  have hb : (b:ℤ) = 2*r+1 := by exact_mod_cast hr
  have hd : (j.val:ℤ) ≡ k.val [ZMOD b] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(k.val:ℤ)-j.val+r*m,?_⟩
    linear_combination (j.val - (k.val:ℤ)) * hb + (r:ℤ) * ht
  apply Fin.ext
  exact (Nat.mod_eq_of_lt j.isLt).symm.trans
    (Eq.trans (Int.natCast_modEq_iff.mp hd) (Nat.mod_eq_of_lt k.isLt))

end RegularDissection.Blocks.Phase
