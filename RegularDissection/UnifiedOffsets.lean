import RegularDissection.UnifiedCounts

/-! A full dihedral list can realize any translate pattern and any of
its dihedral images. It need not be collinear or equally spaced. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Unified
variable {ι : Type*} [Fintype ι] {a : ℕ} [NeZero a] {p : Weight}

def translations (u : ι → Plane) : ι → Motion := fun i => IsometryEquiv.constVAdd (u i)

def pattern (u : ι → Plane) (p : Weight) := ∑ j, shift (u j) p

theorem translation_total (u : ι → Plane) (p : Weight) :
    total (translations u) p = pattern u p := by
  funext x
  rw [total,pattern,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change p (-u j+x) = p (x-u j)
  rw [sub_eq_neg_add]

omit [NeZero a] in
theorem pattern_turn (i : Fin a) (u : ι → Plane) (p : Weight) :
    pattern u (turn i p) = turn i (pattern (fun j => spin i (u j)) p) := by
  funext x
  simp only [pattern,Finset.sum_apply,turn,shift,map_sub]

theorem pattern_flip (u : ι → Plane) (p : Weight) :
    pattern u (reflect p) = reflect (pattern (fun j => reflectLinear (u j)) p) := by
  funext x
  simp only [pattern,Finset.sum_apply,reflect,shift]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg p (map_sub reflectLinear _ _)

theorem rotated_tile (hp : HasRule p) (u : ι → Plane) (i : Fin a) :
    OrbitTiling a (full a (translations u)) (pattern (fun j => spin i (u j)) p) := by
  refine ⟨turn i p,hp.turn i,Filter.EventuallyEq.of_eq ?_⟩
  rw [full_total,translation_total,pattern_turn,dihedralSum_turn]

theorem flipped_tile (hp : HasRule p) (u : ι → Plane) (i : Fin a) :
    OrbitTiling a (full a (translations u))
      (pattern (fun j => spin i (reflectLinear (u j))) p) := by
  refine ⟨reflect (turn i p),(hp.turn i).reflect,Filter.EventuallyEq.of_eq ?_⟩
  rw [full_total,translation_total,pattern_flip,pattern_turn,dihedralSum_reflect,dihedralSum_turn]

theorem two_patterns (hp : HasRule p) (u : ι → Plane) (i k : Fin a) :
    OrbitTiling a (anchored a (translations u))
      (p + (pattern (fun j => spin i (u j)) p +
        pattern (fun j => spin k (reflectLinear (u j))) p)) := by
  apply (anchored_tile (translations u) hp i k).transfer
  have hd (v w : Weight) : pattern u (v+w) = pattern u v + pattern u w := by
    simp only [pattern,shift_add,Finset.sum_add_distrib]
  apply Filter.EventuallyEq.of_eq
  rw [translation_total,pair,hd,pattern_turn,pattern_flip,pattern_turn,
    dihedralSum_add,dihedralSum_add,dihedralSum_turn,dihedralSum_reflect,
    dihedralSum_turn,dihedralSum_add,dihedralSum_add]

end RegularDissection.Unified
