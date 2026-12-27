import RegularDissection.BandRealize

/-! Follow one patch along its actual bar. Physical positions determine
both the fractional coordinates and the slot of each copy uniquely. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {v : XY}

omit [NeZero m] in
theorem stop_plus (s h g : ℤ) : stop m (s+h) (s+g) = s + stop m h g := by
  unfold stop
  rw [show s+g-(s+h) = g-h by omega,add_assoc]

namespace Track
variable (T : Track m v)

def tip (k : Fin m) (p : XY) := p + (k.val • v - vec (T.col k) (T.ht k))

theorem tip_mem {p : XY} (hp : p ∈ T.patch) (k : Fin m) : T.tip k p ∈ T.area k :=
  ⟨p,hp,rfl⟩

theorem follow (k : Fin m) (p : XY) (j : ℤ) :
    cell 0 p j + k.val • v = cell (T.col k) (T.tip k p) (T.ht k+j) := by
  have he : vec (T.col k) (T.ht k+j) = vec (T.col k) (T.ht k) + vec 0 j := by
    ext <;> simp [vec]
  unfold cell tip
  rw [he,Nat.cast_zero]
  abel

theorem roof_row {i : ℕ} (hi : i < T.width) (h : ℤ) (p : XY) :
    roof (T.row h) i p = T.band i h p := by
  have hl : i < (T.row h).length := by simpa using hi
  rw [roof,entry,List.getElem?_eq_getElem hl,Option.getD_some]
  simp only [Track.row,List.getElem_ofFn]

theorem roof_tip {p : XY} (hp : p ∈ T.patch) (k : Fin m) (h : ℤ) :
    roof (T.row h) (T.col k) (T.tip k p) = T.ht k + h := by
  rw [T.roof_row (T.col_lt k)]
  exact T.band_at h (T.tip_mem hp k)

def baseCells (h g : ℤ) := ⋃ j ∈ Finset.Ico h (stop m h g), (·+vec 0 j) '' T.patch

theorem base_shape (h g : ℤ) : Shape (T.baseCells h g) :=
  Shape.finite_union fun _ _ => T.shape.push _

theorem base_mem {h g : ℤ} {z : XY} :
    z ∈ T.baseCells h g ↔ ∃ p ∈ T.patch, ∃ j, h ≤ j ∧ j < stop m h g ∧ z = cell 0 p j := by
  simp only [baseCells,mem_iUnion,Finset.mem_Ico,mem_image]
  constructor
  · rintro ⟨j,⟨hl,hu⟩,p,hp,rfl⟩
    exact ⟨p,hp,j,hl,hu,by simp [cell]⟩
  rintro ⟨p,hp,j,hl,hu,rfl⟩
  exact ⟨j,⟨hl,hu⟩,p,hp,by simp [cell]⟩

theorem unique_copy {p q : XY} (hp : p ∈ T.patch) (hq : q ∈ T.patch)
    (s t : ℤ) (k l : Fin m)
    (he : cell 0 p s + k.val • v = cell 0 q t + l.val • v) : k = l := by
  rw [T.follow,T.follow] at he
  have ha := T.tip_mem hp k
  have hb := T.tip_mem hq l
  obtain ⟨ec,ep,_⟩ := cell_inj (T.inside k ha) (T.inside l hb) he
  by_contra hne
  exact disjoint_left.mp (T.free k l hne ec) ha (ep ▸ hb)

end Track
end RegularDissection.Bands
