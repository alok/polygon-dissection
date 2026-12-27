import RegularDissection.OrbitTiling

/-! Build the same family of motions from two arms meeting at a point.
The two steps may be different rotations of a common vector, with opposite signs. -/

noncomputable section
open Set Pentagon Filter

namespace RegularDissection
variable {n s : ℕ}

def arms (s : ℕ) (u v : Plane) (p : Weight) : Weight :=
  p + ∑ j : Fin s, (shift ((j.val + 1 : ℝ) • u) p + shift ((j.val + 1 : ℝ) • v) p)

def armMotions (n s : ℕ) (A : Plane) :
    Fin n ⊕ (Fin s × (Fin n × Bool)) → (Plane ≃ᵢ Plane)
  | .inl i => (spin i).toIsometryEquiv.symm
  | .inr (j,ib) =>
    (IsometryEquiv.constVAdd ((j.val+1 : ℝ) • A)).trans (around ib)

theorem shifted_total {ι : Type*} [Fintype ι] (u : Plane)
    (f : ι → (Plane ≃ᵢ Plane)) (p : Weight) :
    total (fun i => (IsometryEquiv.constVAdd u).trans (f i)) p = total f (shift u p) := by
  funext x
  apply Finset.sum_congr rfl
  intro i _
  change p (-u + (f i).symm x) = p ((f i).symm x - u)
  rw [sub_eq_add_neg, add_comm]

theorem arm_total (n s : ℕ) (A : Plane) (p : Weight) :
    total (armMotions n s A) p =
      rotations n p + ∑ j : Fin s, dihedralSum n (shift ((j.val+1 : ℝ) • A) p) := by
  simp_rw [← around_sum, ← shifted_total]
  funext x
  rw [total, Fintype.sum_sum_type, Fintype.sum_prod_type, Pi.add_apply, Finset.sum_apply]
  rfl

theorem shift_turn (p : Weight) (i : Fin n) (u : Plane) (r : ℝ) :
    shift (r • u) (turn i p) = turn i (shift (r • spin i u) p) := by
  funext x
  simp only [shift, turn, map_sub, map_smul]

theorem shift_reflect (p : Weight) (u : Plane) (r : ℝ) :
    shift (r • u) (reflect p) = reflect (shift (r • reflectLinear u) p) := by
  funext x
  change p (reflectLinear (x - r • u)) = p (reflectLinear x - r • reflectLinear u)
  rw [map_sub, map_smul]

theorem OrbitTiling.arms [NeZero n] {p : Weight} (hp : HasRule p)
    (s : ℕ) (A : Plane) (i j : Fin n) :
    OrbitTiling n (armMotions n s A)
      (RegularDissection.arms s (spin i A) (spin j (reflectLinear A)) p) := by
  refine ⟨turn i p + reflect (turn j p), (hp.turn i).add (hp.turn j).reflect, ?_⟩
  apply Filter.EventuallyEq.of_eq
  have hh : rotations n (reflect (turn j p)) = rotations n (reflect p) := by
    rw [reflect_turn, rotations_turn]
  rw [arm_total, rotations_add, rotations_turn, hh, RegularDissection.arms, dihedralSum_add,
    dihedralSum_sum]
  change dihedralSum n p + _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [shift_add, shift_turn, shift_reflect, shift_turn, dihedralSum_add, dihedralSum_reflect,
      dihedralSum_turn, dihedralSum_turn, dihedralSum_add]

theorem arm_dissection {A : Plane} (hn : 3 ≤ n)
    (h : OrbitTiling n (armMotions n s A) (mark (Fan.half n))) :
    CanDissect n (n * (2*s+1)) :=
  h.complete hn (by simp; ring)

end RegularDissection
