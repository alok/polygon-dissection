import RegularDissection.UnifiedOrbit
import RegularDissection.Subgroup
import RegularDissection.RayFamily

/-! The two older motion tables give special cases of one counting rule.
Equalities are pointwise, including all seams. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Unified
open Blocks
variable {a b s : ℕ}

def offsets (s : ℕ) (A : Plane) (j : Fin s) : Motion :=
  IsometryEquiv.constVAdd ((j.val+1 : ℝ) • A)

theorem offsets_total (s : ℕ) (A : Plane) (w : Weight) :
    total (offsets s A) w = ∑ j : Fin s, shift ((j.val+1 : ℝ) • A) w := by
  funext x
  rw [total,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  let u := (j.val+1 : ℝ) • A
  change w (-u+x) = w (x-u)
  rw [sub_eq_neg_add]

theorem arms_eq (a s : ℕ) (A : Plane) (w : Weight) :
    total (armMotions a s A) w = total (anchored a (offsets s A)) w := by
  rw [arm_total,anchored_total,offsets_total,dihedralSum_sum,add_comm]

theorem rays_eq (a s : ℕ) (A : Plane) (w : Weight) :
    total (Tri.rays a s A) w =
      total (family a (fun _ : Unit => IsometryEquiv.refl Plane) (offsets s A)) w := by
  rw [Tri.ray_total,family_total,offsets_total]
  have he : total (fun _ : Unit => IsometryEquiv.refl Plane) w = w := by
    funext x
    rw [total,Fintype.sum_unique]; rfl
  rw [he]
  congr 1
  funext x
  simp only [rotations,Finset.sum_apply]
  exact Finset.sum_comm

variable [NeZero a] [NeZero b]

theorem copies_eq (w : Weight) : copies a b w = dihedralSum a w := by
  funext x
  rw [copies,dihedralSum,Pi.add_apply,rotations,rotations,← Finset.sum_add_distrib]
  simp only [← high_neg,high_spin]
  exact Equiv.sum_comp (Equiv.neg (Fin a)) (fun i => w (spin i x) + w (reflectLinear (spin i x)))

def ends (g : Motion) (e : Bool) := if e then g else IsometryEquiv.refl Plane

theorem count_eq (D : Steps a b) (E : Set Plane) :
    D.count E = total (full a (ends D.G)) (mark E) := by
  have he : total (ends D.G) (mark E) = D.ends (mark E) := by
    funext x
    rw [total,Fintype.sum_bool,add_comm]
    rfl
  rw [full_total,he,← copies_eq (b := b)]
  exact funext (D.count_copies E)

end RegularDissection.Unified
