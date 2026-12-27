import RegularDissection.BandSum

/-! The m copies of a small patch along a bar. Record both integer
coordinates and the part inside the corresponding unit square. -/
noncomputable section
open Set
open scoped Classical
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {v : XY}

def residue (v : XY) (i j : ℤ) (S : Set XY) := (· + (v-vec i j)) '' S

theorem mem_residue {i j : ℤ} {S : Set XY} {p : XY} :
    p ∈ residue v i j S ↔ p - (v-vec i j) ∈ S := by
  constructor
  · rintro ⟨q,hq,rfl⟩; simpa using hq
  exact fun h => ⟨_,h,sub_add_cancel _ _⟩

structure Track (m : ℕ) [NeZero m] (v : XY) where
  patch : Set XY
  shape : Shape patch
  col : Fin m → ℕ
  ht : Fin m → ℤ
  start : col 0 = 0
  low : ht 0 = 0
  inside : ∀ k, residue (k.val • v) (col k) (ht k) patch ⊆ unit
  free : ∀ i j, i ≠ j → col i = col j →
    Disjoint (residue (i.val • v) (col i) (ht i) patch)
      (residue (j.val • v) (col j) (ht j) patch)

namespace Track
variable (T : Track m v)

def area (k : Fin m) := residue (k.val • v) (T.col k) (T.ht k) T.patch

theorem area_shape (k : Fin m) : Shape (T.area k) := T.shape.push _

@[simp] theorem area_zero : T.area 0 = T.patch := by
  simp [area,residue,T.start,T.low,vec,show ((0,0):XY) = 0 from rfl]

theorem unit_patch : T.patch ⊆ unit := T.area_zero ▸ T.inside 0

def dot (k : Fin m) (h : ℤ) : Glyph :=
  Glyph.atom (T.area k) (T.area_shape k) (T.inside k) (T.ht k + h)

def part (i : ℕ) (k : Fin m) (h : ℤ) : Glyph :=
  if T.col k = i then T.dot k h else 0

def band (i : ℕ) (h : ℤ) : Glyph := ∑ k, T.part i k h

def width := Finset.univ.sup T.col + 1

theorem col_lt (k : Fin m) : T.col k < T.width :=
  Nat.lt_succ_of_le (Finset.le_sup (f := T.col) (Finset.mem_univ _))

def row (h : ℤ) : List Glyph := List.ofFn (fun i : Fin T.width => T.band i h)

@[simp] theorem row_len (h : ℤ) : (T.row h).length = T.width := List.length_ofFn

theorem part_apart (i : ℕ) {j k : Fin m} (hj : j ≠ k) (h g : ℤ) :
    (T.part i j h).Apart (T.part i k g) := by
  unfold part
  split_ifs with hj' hk'
  · exact Glyph.atom_apart (T.free _ _ hj (hj'.trans hk'.symm))
  all_goals intro p; simp

theorem band_at {k : Fin m} {p : XY} (h : ℤ) (hp : p ∈ T.area k) :
    T.band (T.col k) h p = T.ht k + h := by
  rw [band,Glyph.sum_val,Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · simp [part,dot,Glyph.atom,hp]
  intro j _ hj
  by_cases e : T.col j = T.col k
  · have hz : p ∉ T.area j := disjoint_left.mp (T.free _ _ hj.symm e.symm) hp
    simp [part,e,dot,Glyph.atom,hz]
  simp [part,e]

theorem band_out {i : ℕ} {p : XY} (h : ℤ) (ha : ∀ k, T.col k = i → p ∉ T.area k) :
    T.band i h p = 0 := by
  rw [band,Glyph.sum_val]
  apply Finset.sum_eq_zero
  intro k _
  by_cases he : T.col k = i
  · simp [part,he,dot,Glyph.atom,ha k he]
  simp [part,he]

end Track
end RegularDissection.Bands
