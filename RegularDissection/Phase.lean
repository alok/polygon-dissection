import RegularDissection.DirectionCriterion

/-! Angles are integers in units π/(ab). The step vector is itself
a vertex. -/
noncomputable section
namespace RegularDissection.Blocks
variable {a b : ℕ}

structure Phase (a b : ℕ) where
  rows : 2 ≤ a
  layers : 3 ≤ b
  odd : Odd b
  l : Fin b
  g : ℤ
  places : (g = b ∧ (a:ℤ)*b ≡ b [ZMOD 2*b]) ∨
    (g = (b:ℤ)-1 ∧ (a:ℤ)*b ≡ 0 [ZMOD 2*b])
  shift : (a:ℤ)*b-2-4*l.val ≡ g [ZMOD 2*b]

namespace Phase

theorem exists_phase (ha : 2 ≤ a) (hb : 3 ≤ b) (ho : Odd b) : Nonempty (Phase a b) := by
  have hb' : b = 2*(b/2)+1 := by obtain ⟨m,hm⟩ := ho; omega
  rcases Nat.even_or_odd a with ⟨k,hk⟩|⟨k,hk⟩
  · have hn : (a:ℤ)*b = 2*b*k := by rw [hk]; push_cast; ring
    have hz : (a:ℤ)*b ≡ 0 [ZMOD 2*b] :=
      Int.modEq_zero_iff_dvd.mpr ⟨k,hn⟩
    by_cases h : b/2 % 2 = 0
    · refine ⟨ha,hb,ho,⟨b/4,by omega⟩,(b:ℤ)-1,.inr ⟨rfl,hz⟩,?_⟩
      apply Int.modEq_iff_add_fac.mpr
      refine ⟨1-(k:ℤ),?_⟩
      have he : 4*((b/4:ℕ):ℤ) = (b:ℤ)-1 := by omega
      dsimp only; rw [hn,he]; ring
    refine ⟨ha,hb,ho,⟨(3*b)/4,by omega⟩,(b:ℤ)-1,.inr ⟨rfl,hz⟩,?_⟩
    apply Int.modEq_iff_add_fac.mpr
    refine ⟨2-(k:ℤ),?_⟩
    have he : 4*(((3*b)/4:ℕ):ℤ) = 3*(b:ℤ)-1 := by omega
    dsimp only; rw [hn,he]; ring
  have hn : (a:ℤ)*b = b + 2*b*k := by rw [hk]; push_cast; ring
  have hz : (a:ℤ)*b ≡ b [ZMOD 2*b] :=
    (Int.modEq_iff_add_fac.mpr ⟨k,hn⟩).symm
  refine ⟨ha,hb,ho,⟨b/2,by omega⟩,b,.inl ⟨rfl,hz⟩,?_⟩
  apply Int.modEq_iff_add_fac.mpr
  refine ⟨1-(k:ℤ),?_⟩
  have he : 4*((b/2:ℕ):ℤ) = 2*(b:ℤ)-2 := by omega
  dsimp only; rw [hn,he]; ring

variable (p : Phase a b)

def first (j : Fin b) : ℤ := 2*(p.l.val:ℤ) - 2*j.val - a*b - 1
def second (j : Fin b) : ℤ := -3 - 2*(p.l.val:ℤ) - 2*j.val

theorem diff (j : Fin b) : p.second j ≡ p.first j + p.g [ZMOD 2*b] := by
  have h := p.shift.add_left (p.first j)
  rw [show p.first j + ((a:ℤ)*b-2-4*p.l.val) = p.second j by unfold first second; ring] at h
  exact h

theorem bounds : (b:ℤ)-1 ≤ p.g ∧ p.g ≤ b := by
  rcases p.places with ⟨h,_⟩|⟨h,_⟩ <;> omega

theorem separate (j : Fin b) : ¬p.first j ≡ p.second j [ZMOD 2*b] := by
  intro h
  have hd := Int.left_modEq_add_iff.mp (h.trans (p.diff j))
  have hl := p.layers
  have hb := p.bounds
  have := Int.le_of_dvd (by omega : 0 < p.g) hd
  omega

end Phase
end RegularDissection.Blocks
