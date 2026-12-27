import RegularDissection.TriangleCover

/-! Sorting the three fractional parts selects exactly one dihedral
representative off their pairwise ties. -/
noncomputable section
open Set Pentagon Filter
open OddFour (polygon reflect_mem_polygon_iff)
open scoped Classical
namespace RegularDissection.Tri

def increasing (a b c : ℝ) : ℕ := if a < b ∧ b < c then 1 else 0

theorem six_orders {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    increasing a b c + increasing c a b + increasing b c a +
    (increasing a c b + increasing c b a + increasing b a c) = 1 := by
  unfold increasing
  rcases lt_or_gt_of_ne hab with hab|hab <;>
    rcases lt_or_gt_of_ne hac with hac|hac <;>
    rcases lt_or_gt_of_ne hbc with hbc|hbc <;>
    first | linarith | simp [*,not_lt_of_ge (le_of_lt hab),not_lt_of_ge (le_of_lt hac),
      not_lt_of_ge (le_of_lt hbc)]

theorem spin_iff (i : Fin 3) (x : Plane) : spin i x ∈ polygon 3 ↔ x ∈ polygon 3 :=
  ⟨fun hx => by simpa only [spin_neg_spin] using spin_mem (-i) hx,spin_mem i⟩

theorem part_spin (N : ℕ) (i j : Fin 3) (x : Plane) :
    part N i (spin j x) = part N (i-j) x := by rw [part,bary,coord_spin]; rfl

theorem part_reflect (N : ℕ) (i : Fin 3) (x : Plane) :
    part N i (reflectIsometry x) = part N (-i) x := by
  change part N i (reflectLinear x) = _
  rw [part,bary,coord_reflect]; rfl

theorem order_count {N : ℕ} (hN : 0 < N) :
    dihedralSum 3 (mark (selected N)) =ᶠ[residual Plane] mark (polygon 3) := by
  filter_upwards [parts_diff hN (by decide : (0:Fin 3) ≠ 1),
    parts_diff hN (by decide : (0:Fin 3) ≠ 2),parts_diff hN (by decide : (1:Fin 3) ≠ 2)]
    with x h₁ h₂ h₃
  simp only [dihedralSum,rotations,reflect,Pi.add_apply,Fin.sum_univ_three,
    mark_apply,selected,mem_ofPred_eq,reflect_mem_polygon_iff,spin_iff]
  by_cases hx : x ∈ polygon 3
  · simp only [hx,true_and,ite_true,ordered,part_reflect,part_spin]
    exact six_orders h₁ h₂ h₃
  simp [hx]

end RegularDissection.Tri
