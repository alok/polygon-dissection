import RegularDissection.BandAlign

/-! A short list of geometric properties sufficient for the group
calculation. We will verify them using actual placements of bars. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {v : XY} {S : Set XY}

structure Bars (m : ℕ) [NeZero m] extends Moves Glyph m where
  across : ∀ a b c : Glyph, a.Combines b c → toMoves.Separate a b c
  periodic : ∀ a b : Glyph, (∀ p, a p ≡ b p [ZMOD m]) → act [a] [b]

namespace Bars
variable (R : Bars m)

def accepts (v : XY) : Prop :=
  ∀ T : Track m v, ∀ i j : ℤ, R.act (T.row i) (T.row j)

theorem separate {a b : Glyph} (h : a.Apart b) : ∀ k, Commute (R.base a) (R.slot k b) :=
  (R.across a b (a+b) ⟨h,Glyph.add_val a b⟩).commutes

theorem base_split {a b c : Glyph} (h : a.Combines b c) :
    R.base c = R.base a * R.base b :=
  (R.across b a c ⟨h.1.symm,fun p => (h.2 p).trans (add_comm _ _)⟩).join

theorem base_add {a b : Glyph} (h : a.Apart b) : R.base (a+b) = R.base a * R.base b :=
  R.base_split ⟨h,Glyph.add_val a b⟩

theorem atom_transfer (ha : R.accepts v) (T : Track m v)
    (hd : ∀ k : Fin m, k ≠ 0 → Disjoint T.patch (T.area k))
    (h : ℤ) {g : Glyph} (hg : ∀ p, p ∉ T.patch → g p = 0) (j : ℕ) :
    Commute (R.base (Glyph.atom T.patch T.shape T.unit_patch h)) (R.slot j g) := by
  have h₀ (p : XY) (hp : p ∈ T.patch) (z : ℤ) : T.band 0 z p = z := by
    have hr := T.band_at (k := 0) z (by simpa only [Track.area_zero] using hp : p ∈ T.area 0)
    simpa only [T.start,T.low,zero_add] using hr
  have h₁ (p : XY) (hp : p ∈ T.patch) (z : ℤ) (i : ℕ) (hi : 0 < i) : T.band i z p = 0 := by
    apply T.band_out
    intro k hk
    exact disjoint_left.mp (hd k (by rintro rfl; rw [T.start] at hk; omega)) hp
  let u := T.row 0
  let w := T.row h
  have hrow (z : ℤ) : T.row z = T.band 0 z :: (T.row z).tail := by
    have he : (T.row z)[0]? = some (T.band 0 z) := by
      have hp : 0 < (T.row z).length := by rw [Track.row_len]; exact T.start ▸ T.col_lt 0
      rw [List.getElem?_eq_getElem hp]
      simp only [Track.row,List.getElem_ofFn]
    cases hx : T.row z with
    | nil => simp [hx] at he
    | cons a u => simp [hx] at he; rw [he,List.tail_cons]
  have hh : R.act u (T.band 0 h :: w.tail) := by
    have he := ha T 0 h
    rw [hrow h] at he
    exact he
  let a₀ := (T.band 0 h).cut T.shape.compl
  have hc : a₀.Combines (Glyph.atom T.patch T.shape T.unit_patch h) (T.band 0 h) := by
    constructor <;> intro p <;> by_cases hp : p ∈ T.patch <;>
      simp [a₀,Glyph.cut,Glyph.atom,hp,h₀]
  have htail (z : ℤ) (a : Glyph) (ha : a ∈ (T.row z).tail) : a.Apart g := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
    simp only [List.getElem_tail,Track.row,List.getElem_ofFn]
    intro p
    by_cases hp : p ∈ T.patch
    · exact .inl (h₁ p hp z _ (by omega))
    exact .inr (hg p hp)
  have hu : (T.band 0 0).Apart g := by
    intro p
    by_cases hp : p ∈ T.patch
    · exact .inl (h₀ p hp 0)
    exact .inr (hg p hp)
  have hv : a₀.Apart g := by
    intro p
    by_cases hp : p ∈ T.patch
    · exact .inl (by simp [a₀,Glyph.cut,hp])
    exact .inr (hg p hp)
  refine R.transfer hh (R.across _ _ _ hc) ?_ ?_ j
  · intro a ha'
    rw [show u = T.band 0 0 :: (T.row 0).tail from hrow 0,List.mem_cons] at ha'
    rcases ha' with rfl|ha'
    · exact R.separate hu
    exact R.separate (htail 0 _ ha')
  · intro a ha'
    rcases List.mem_cons.mp ha' with rfl|ha'
    · exact R.separate hv
    exact R.separate (htail h _ ha')

end Bars
end RegularDissection.Bands
