import RegularDissection.BandLocal

/-! The next free level below a sloping line in each column. -/
noncomputable section
open Set
open scoped Classical
namespace RegularDissection.Bands

def slope (a c : ℝ) (i : ℕ) (p : XY) := a * (i + p.1) + p.2 - c

theorem slope_aff (a c : ℝ) (i : ℕ) : Aff (slope a c i) :=
  ((((Aff.const i).add Aff.x).scale a).add Aff.y).sub (.const c)

def incline (a c : ℝ) (i : ℕ) : Glyph where
  val p := if p ∈ unit then -⌊slope a c i p⌋ else 0
  finite := by
    have h := (slope_aff a c i).finite_floor (Subset.refl _)
    apply ((h.image Neg.neg).insert 0).subset
    rintro _ ⟨p,rfl⟩
    dsimp only; split
    · exact mem_insert_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (by assumption)))
    simp
  test j := by
    have he : {p | (if p ∈ unit then -⌊slope a c i p⌋ else 0) = j} =
        (unit ∩ {p | ⌊slope a c i p⌋ = -j}) ∪ (if 0 = j then unitᶜ else ∅) := by
      ext p
      by_cases h : p ∈ unit <;> by_cases hj : 0 = j <;> simp [*,neg_eq_iff_eq_neg]
    rw [he]
    apply Shape.union (unit_shape.inter ((slope_aff a c i).floor_set _))
    split
    · exact unit_shape.compl
    exact Shape.empty
  out _ hp := ite_eq_right hp

theorem incline_at (a c : ℝ) (i : ℕ) {p : XY} (hp : p ∈ unit) :
    incline a c i p = -⌊slope a c i p⌋ := ite_eq_left hp

theorem incline_raise (a c : ℝ) (i k : ℕ) {p : XY} (hp : p ∈ unit) :
    incline a (c+k) i p = incline a c i p + k := by
  rw [incline_at _ _ _ hp,incline_at _ _ _ hp]
  rw [show slope a (c+k) i p = slope a c i p - k by unfold slope; ring,Int.floor_sub_natCast]
  omega

theorem incline_translate (a c : ℝ) (i k : ℕ) :
    incline a c (i+k) = incline a (c-a*k) i := by
  apply Glyph.ext
  funext p
  by_cases hp : p ∈ unit
  · rw [incline_at _ _ _ hp,incline_at _ _ _ hp]
    unfold slope
    push_cast
    ring_nf
  rw [Glyph.out _ p hp,Glyph.out _ p hp]

theorem slope_move {v : XY} {a : ℝ} (hv : a*v.1 + v.2 = 0) (c : ℝ) (i k : ℕ)
    (p : XY) (j : ℕ) (l : ℤ) :
    slope a c (i+j) (p + (k • v - vec j l)) = slope a c i p - l := by
  simp only [slope,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,vec]
  rw [Prod.smul_fst,Prod.smul_snd,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  linear_combination (k:ℝ) * hv

variable {m : ℕ} [NeZero m] {v : XY} {a : ℝ}

theorem Track.aligned (T : Track m v) (hv : a*v.1 + v.2 = 0)
    (c : ℝ) (i : ℕ) {j : ℤ} (he : ∀ p ∈ T.patch, incline a c i p = j) (k : Fin m) :
    localize (incline a c (i+T.col k)) (wrap (k.val • v) '' T.patch) = T.dot k j := by
  rw [← T.area_wrap]
  apply localize_atom (T.area_shape k) (T.inside k)
  rintro _ ⟨p,hp,rfl⟩
  have h₁ := he p hp
  rw [incline_at _ _ _ (T.unit_patch hp)] at h₁
  have h₂ := T.inside k (mem_image_of_mem _ hp)
  dsimp only at h₂ ⊢
  rw [incline_at _ _ _ h₂,slope_move hv,Int.floor_sub_intCast]
  omega

end RegularDissection.Bands
