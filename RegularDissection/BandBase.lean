import RegularDissection.BandPaste

/-! Interpret height tables as lower sets in the plane. -/
noncomputable section
open Set
namespace RegularDissection.Bands

def ground (u : List Glyph) := region u.length fun i p j => j < roof u i p
def tilted (a c : ℝ) := {p : XY | a*p.1 + p.2 < c}
def flat := tilted 0 0

variable {z p : XY} {i n : ℕ} {j : ℤ} {u v : List Glyph} {m : ℕ} {D : Set XY}

theorem cell_range (hp : p ∈ unit) (j : ℤ) :
    (i : ℝ) ≤ (cell i p j).1 ∧ (cell i p j).1 < i+1 := by
  simp only [cell,vec,Prod.fst_add,Int.cast_natCast]
  constructor <;> linarith [hp.1.1,hp.1.2]

theorem cell_zone (hi : i < n) (hp : p ∈ unit) (j : ℤ) : cell i p j ∈ zone 0 n := by
  have hs := cell_range (i := i) hp j
  have hl : (i:ℝ) + 1 ≤ n := by exact_mod_cast hi
  exact ⟨(Nat.cast_nonneg _).trans hs.1,hs.2.trans_le hl⟩

theorem cell_repr (hz : z ∈ zone 0 n) :
    ∃ i < n, ∃ p ∈ unit, ∃ j, z = cell i p j := by
  have he := Int.floor_nonneg.mpr hz.1
  have hi : ⌊z.1⌋ < (n : ℤ) := Int.floor_lt.mpr (by simpa using hz.2)
  refine ⟨⌊z.1⌋.toNat,by omega,(Int.fract z.1,Int.fract z.2),
    ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,Int.fract_nonneg _,Int.fract_lt_one _⟩,⌊z.2⌋,?_⟩
  ext <;> simp only [cell,vec,Prod.fst_add,Prod.snd_add,Int.toNat_of_nonneg he,
    Int.fract_add_floor]

theorem mem_ground (hi : i < u.length) (hp : p ∈ unit) :
    cell i p j ∈ ground u ↔ j < roof u i p :=
  (mem_region hp).trans (and_iff_right hi)

theorem down_cell (i : ℕ) (p : XY) (j k : ℤ) :
    down k (cell i p j) = cell i p (j-k) := by
  ext <;> simp [down,cell,vec]
  ring

theorem Rise.layer {r : ℤ} (h : Rise m D u v r) :
    Layer m D 0 u.length (ground u) (ground v) r := by
  have hh {i : ℕ} (hi : i < u.length) {p} (hp : p ∈ unit) (j : ℤ) :
      down r (cell i p j) ∈ ground v ↔ j < liftBy (roof v) r i p := by
    rw [down_cell,mem_ground (h.size ▸ hi) hp,sub_lt_iff_lt_add]
    rfl
  constructor
  · intro z hz
    obtain ⟨i,hi,p,hp,j,rfl⟩ := cell_repr hz
    rw [mem_ground hi hp,hh hi hp]
    exact fun ht => ht.trans_le (h.le i hi p hp)
  have he : band 0 u.length (ground u) (ground v) r =
      slab u.length (roof u) (liftBy (roof v) r) := by
    ext z
    constructor
    · rintro ⟨hz,ha,hb⟩
      obtain ⟨i,hi,p,hp,j,rfl⟩ := cell_repr hz
      exact (mem_slab hp).mpr ⟨hi,le_of_not_gt (mt (mem_ground hi hp).mpr ha),
        (hh hi hp j).mp hb⟩
    rintro ⟨i,hi,p,hp,j,⟨ha,hb⟩,rfl⟩
    exact ⟨cell_zone hi hp j,mt (mem_ground hi hp).mp (not_lt.mpr ha),(hh hi hp j).mpr hb⟩
  rw [he]
  exact h.paved

theorem Up.reach [NeZero m] (hd : north ∈ D) (h : Up m D u v) :
    Reach m D 0 u.length (ground u) (ground v) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r.toNat,fun n hn => ?_⟩
  have hl : r ≤ (m : ℤ) * n := by
    have hp : (1:ℤ) ≤ m := int_pos
    have := mul_le_mul_of_nonneg_right hp (Int.natCast_nonneg n)
    rw [one_mul] at this
    omega
  simpa only [Int.cast_mul, Int.cast_natCast] using
    (hr.enlarge hd hl (dvd_mul_right _ _)).layer

end RegularDissection.Bands
