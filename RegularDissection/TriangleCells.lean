import RegularDissection.TriangleOffsets

/-! A single open-sided cell for each of the two integer levels. The
lower endpoint is included, so no grid line needs to be excluded. -/
noncomputable section
open Set Pentagon
open OddFour (polygon)
open scoped Classical
namespace RegularDissection.Tri

def sorted (a b c : ℝ) := 0 ≤ a ∧ a < b ∧ b < c ∧ c < 1

theorem sorted_iff (a b c : ℝ) (i j k : ℤ) :
    sorted (a-i) (b-j) (c-k) ↔
    ⌊a⌋ = i ∧ ⌊b⌋ = j ∧ ⌊c⌋ = k ∧
      Int.fract a < Int.fract b ∧ Int.fract b < Int.fract c := by
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃⟩
    have ha : ⌊a⌋ = i := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
    have hb : ⌊b⌋ = j := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
    have hc : ⌊c⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
    exact ⟨ha,hb,hc,by simpa only [Int.fract,ha,hb] using h₁,
      by simpa only [Int.fract,hb,hc] using h₂⟩
  rintro ⟨rfl,rfl,rfl,h₁,h₂⟩
  exact ⟨Int.fract_nonneg _,h₁,h₂,Int.fract_lt_one _⟩

def seed (N : ℕ) (L : ℤ) := {x | sorted (bary N 0 x) (bary N 1 x) (bary N 2 x - L)}

theorem seed_rule (N : ℕ) (L : ℤ) : HasRule (mark (seed N L)) := by
  have h₀ := bary_coord N 0
  have h₁ := bary_coord N 1
  have h₂ := (bary_coord N 2).sub (Coordinate.const L)
  exact HasRule.mark (((Coordinate.const 0).le h₀).both
    ((h₀.lt h₁).both ((h₁.lt h₂).both (h₂.lt (Coordinate.const 1)))))

def address (N : ℕ) (x : Plane) : Point := (level N 0 x,level N 1 x)
def height (N : ℕ) (x : Plane) := level N 0 x + level N 1 x + level N 2 x

theorem seed_iff {N : ℕ} (hN : 0 < N) (x : Plane) (q : Point) (L : ℤ) :
    x - offset N q ∈ seed N L ↔ address N x = q ∧ height N x = L ∧ ordered N x := by
  obtain ⟨h₀,h₁,h₂⟩ := bary_offset hN q x
  rw [seed,mem_ofPred_eq,h₀,h₁,h₂,
    show bary N 2 x+q.1+q.2-L = bary N 2 x - ((L-q.1-q.2:ℤ):ℝ) by push_cast; ring,sorted_iff]
  simp only [address,height,ordered,part,level,Prod.ext_iff]
  constructor
  · rintro ⟨he,hf,hg,ho⟩
    exact ⟨⟨he,hf⟩,by omega,ho⟩
  rintro ⟨⟨he,hf⟩,hh,ho⟩
  exact ⟨he,hf,by omega,ho⟩

theorem address_mem {N : ℕ} (hN : 0 < N) (x : Plane) :
    address N x ∈ triangle (height N x) ↔ x ∈ polygon 3 := by
  rw [mem_iff hN]
  simp only [triangle,address,height,level,mem_ofPred_eq,le_add_iff_nonneg_right,Int.floor_nonneg]

end RegularDissection.Tri
