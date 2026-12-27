import RegularDissection.WideRow

/-! The comparison of fractional parts is periodic in a row.
Within a single column we only need to cut at finitely many heights. -/
noncomputable section
open Set
namespace RegularDissection.Bands

def column (h : ℝ) := {p : XY | 0 ≤ p.2 ∧ p.2 < h}

theorem column_shape (h : ℝ) : Shape (column h) :=
  ((Aff.const 0).le Aff.y).inter (Aff.y.lt (.const h))

def selected_column (h : ℝ) := {p ∈ column h | Int.fract p.1 < Int.fract p.2}

theorem selected_shape (h : ℝ) : Shape (zone 0 1 ∩ selected_column h) := by
  let J := Icc (0 : ℤ) ⌊h⌋
  let R := fun j : ℤ => {p : XY | ⌊p.2⌋ = j ∧ p.1 < p.2 - j}
  have hr (j : ℤ) : Shape (R j) :=
    (Aff.y.floor_set j).inter (Aff.x.lt (Aff.y.sub (.const j)))
  have he : zone 0 1 ∩ selected_column h =
      (zone 0 1 ∩ column h) ∩ ⋃ j ∈ J.toFinset, R j := by
    ext p
    simp only [mem_inter_iff,selected_column,mem_ofPred_eq,mem_iUnion,Set.mem_toFinset,R]
    constructor
    · rintro ⟨hz,hp,hl⟩
      refine ⟨⟨hz,hp⟩,⌊p.2⌋,⟨Int.floor_nonneg.mpr hp.1,Int.floor_mono hp.2.le⟩,rfl,?_⟩
      simpa only [Int.fract,Int.floor_eq_zero_iff.mpr (show p.1 ∈ Ico 0 1 from hz),
        Int.cast_zero,sub_zero] using hl
    rintro ⟨⟨hz,hp⟩,j,_,rfl,hl⟩
    refine ⟨hz,hp,?_⟩
    simpa only [Int.fract,Int.floor_eq_zero_iff.mpr (show p.1 ∈ Ico 0 1 from hz),
      Int.cast_zero,sub_zero] using hl
  rw [he]
  exact ((zone_shape 0 1).inter (column_shape h)).inter (.finite_union fun j _ => hr j)

theorem Paved.selected {m N : ℕ} {D : Set XY} (he : east ∈ D) (hm : m ∣ N) :
    Paved m D (zone 0 N ∩ selected_column N) := by
  apply Paved.rows he (selected_shape _) _ hm
  intro p k
  simp [east,selected_column,column,Int.fract_add_natCast]

theorem Paved.plain {m N : ℕ} {D : Set XY} (h : ℝ) (he : east ∈ D) (hm : m ∣ N) :
    Paved m D (zone 0 N ∩ column h) := by
  apply Paved.rows he ((zone_shape _ _).inter (column_shape _)) _ hm
  intro p k
  simp [east,column]

end RegularDissection.Bands
