import RegularDissection.HalfGrid

/-! A rhombus in the basis of its two sides. -/
noncomputable section
open Set Pentagon Filter

namespace RegularDissection
variable {u v A : Plane} {n : ℕ}

namespace Grid

def oblique (hd : 0 < planeDet u v) : Grid where
  u := u
  v := v
  p := fun x => planeDet x v / planeDet u v
  q := fun x => planeDet u x / planeDet u v
  first := by
    simp only [planeDet]
    have h := ((Coordinate.x.scale (v 1)).sub (Coordinate.y.scale (v 0))).div (planeDet u v)
    simpa only [planeDet, mul_comm (v 1),mul_comm (v 0)] using h
  second := ((Coordinate.y.scale (u 0)).sub (Coordinate.x.scale (u 1))).div _
  along := by
    intro x
    unfold planeDet at hd ⊢
    simp only [plane_sub_apply]
    constructor <;> field_simp <;> ring
  across := by
    intro x
    unfold planeDet at hd ⊢
    simp only [plane_sub_apply]
    constructor <;> field_simp <;> ring

theorem represent (hd : 0 < planeDet u v) (x : Plane) :
    (oblique hd).p x • u + (oblique hd).q x • v = x := by
  apply Pentagon.Plane.ext <;> simp only [oblique, plane_add_apply, plane_smul_apply] <;>
    field_simp [hd.ne'] <;> unfold planeDet <;> ring

theorem components (hd : 0 < planeDet u v) (p q : ℝ) :
    (oblique hd).p (p • u + q • v) = p ∧ (oblique hd).q (p • u + q • v) = q := by
  simp only [oblique, planeDet, plane_add_apply, plane_smul_apply]
  constructor <;> apply (div_eq_iff hd.ne').mpr <;> unfold planeDet <;> ring

theorem oblique_swap [NeZero n] (hd : 0 < planeDet u v) (i : Fin n)
    (hu : spin i (reflectIsometry u) = v) : (oblique hd).Swaps i := by
  have hv : spin i (reflectIsometry v) = u := by
    rw [← hu, reflect_spin, reflectIsometry_involutive, spin_spin_neg]
  let f := reflectLinear.trans (spin i)
  have hf : f u = v := hu
  have hg : f v = u := hv
  intro x
  let G := oblique hd
  have he : spin i (reflectIsometry x) = G.q x • u + G.p x • v := by
    calc
      _ = f (G.p x • u + G.q x • v) := congrArg f (represent hd x).symm
      _ = _ := by rw [map_add, map_smul, map_smul, hf, hg, add_comm]
  rw [he]
  exact components hd _ _

end Grid

theorem Direction.rotate [NeZero n] (hu : Direction n A u) (i : Fin n) :
    Direction n A (spin i u) := by
  obtain ⟨j,hj⟩ := hu
  refine ⟨i+j, ?_⟩
  rw [spin_add]
  rcases hj with h|h <;> simp [h]

theorem tile_rhombus [NeZero n] (ha : reflectLinear A = -A) (hu : Direction n A u)
    (hd : 0 < planeDet u v) (i : Fin n) (hv : spin i (reflectIsometry u) = v) :
    OrbitTiling n (armMotions n 1 A) (mark ((Grid.oblique hd).half Grid.square)) := by
  have he : Direction n A v := hv ▸ (hu.reflected ha).rotate i
  exact Grid.half_square _ i (Grid.oblique_swap hd i hv) ha he

end RegularDissection
