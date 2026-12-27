import RegularDissection.TriangleBasis

/-! The three barycentric coordinates sum to the integer N. Only the
ties between fractional parts need to be discarded. -/
noncomputable section
open Set Pentagon Filter
open OddFour (vertex polygon)
namespace RegularDissection.Tri
variable {N : ℕ}

def bary (N : ℕ) (i : Fin 3) (x : Plane) : ℝ := N * basis.coord i x

theorem bary_coord (N : ℕ) (i : Fin 3) : Coordinate (bary N i) :=
  (affine_coordinate _).scale N

theorem bary_sum (N : ℕ) (x : Plane) :
    bary N 0 x + bary N 1 x + bary N 2 x = N := by
  have h := basis.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_three] at h
  rw [bary,bary,bary,← mul_add,← mul_add,h,mul_one]

theorem mem_iff (hN : 0 < N) (x : Plane) :
    x ∈ polygon 3 ↔ 0 ≤ bary N 0 x ∧ 0 ≤ bary N 1 x ∧ 0 ≤ bary N 2 x := by
  have he : polygon 3 = {p | ∀ i, 0 ≤ basis.coord i p} := basis.convexHull_eq_nonneg_coord
  rw [he,mem_ofPred_eq]
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hb (i : Fin 3) : 0 ≤ bary N i x ↔ 0 ≤ basis.coord i x := mul_nonneg_iff_of_pos_left hp
  rw [hb,hb,hb]
  constructor
  · exact fun h => ⟨h 0,h 1,h 2⟩
  rintro ⟨h₀,h₁,h₂⟩ i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

def part (N : ℕ) (i : Fin 3) (x : Plane) := Int.fract (bary N i x)
def level (N : ℕ) (i : Fin 3) (x : Plane) := ⌊bary N i x⌋

def ordered (N : ℕ) (x : Plane) :=
  part N 0 x < part N 1 x ∧ part N 1 x < part N 2 x

theorem parts_diff (hN : 0 < N) {i j : Fin 3} (h : i ≠ j) :
    ∀ᶠ x in residual Plane, part N i x ≠ part N j x := by
  apply (bary_coord _ i).different_fract (bary_coord _ j)
  refine ⟨vertex 3 i,vertex 3 j,?_⟩
  simp only [bary,coord_vertex,ite_true,ite_eq_right h,ite_eq_right h.symm,mul_one,mul_zero]
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  linarith

theorem sum_levels (N : ℕ) {x : Plane} (ho : ordered N x) :
    let L := level N 0 x + level N 1 x + level N 2 x
    L = N-1 ∨ L = N-2 := by
  let L := level N 0 x + level N 1 x + level N 2 x
  have he : part N 0 x + part N 1 x + part N 2 x = N - (L:ℝ) := by
    simp only [L,level,part,Int.fract,Int.cast_add]
    linarith [bary_sum N x]
  have hn : 0 ≤ part N 0 x := Int.fract_nonneg _
  have hu : part N 2 x < 1 := Int.fract_lt_one _
  obtain ⟨h₁,h₂⟩ := ho
  have hh : (N:ℝ)-3 < L ∧ (L:ℝ) < N := by constructor <;> linarith
  have hi : (N:ℤ)-3 < L ∧ L < N := by exact_mod_cast hh
  change L = _ ∨ L = _
  omega

end RegularDissection.Tri
