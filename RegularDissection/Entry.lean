import RegularDissection.Charts

/-! Projecting a set after a subgroup symmetry has no effect. -/
noncomputable section
open scoped Classical
open Set Pentagon
namespace RegularDissection.Blocks
open Steps
variable {a b : ℕ} [NeZero a] [NeZero b]

theorem mark_image (g : Motion) (P : Set Plane) (x : Plane) :
    mark (g '' P) x = mark P (g.symm x) := by
  rw [mark_apply,mark_apply]
  refine if_congr ⟨?_,fun h => ⟨_,h,g.apply_symm_apply _⟩⟩ rfl rfl
  rintro ⟨y,hy,rfl⟩
  rwa [IsometryEquiv.symm_apply_apply]

theorem project_rotation (i : Fin a) (E : Set Plane) :
    project a b (mark ((spin (high b i)).toIsometryEquiv '' E)) = project a b (mark E) := by
  have he (x : Plane) : (spin (high b i)).toIsometryEquiv.symm x = spin (-high b i) x :=
    (spin (high b i)).symm_apply_eq.mpr (spin_spin_neg _ _).symm
  funext x
  symm
  simp only [project,AddMonoidHom.coe_mk,ZeroHom.coe_mk,copies,mark_image,he,Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · refine (Equiv.sum_comp (Equiv.addLeft i) (fun j => mark E (spin (-high b j) x))).symm.trans ?_
    apply Finset.sum_congr rfl
    intro j _
    change mark E (spin (-high b (i+j)) x) = _
    rw [high_add,neg_add,spin_add]
  refine (Equiv.sum_comp (Equiv.addLeft (-i))
    (fun j => mark E (reflectLinear (spin (-high b j) x)))).symm.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  change mark E (reflectLinear (spin (-high b (-i+j)) x)) = _
  rw [high_add,high_neg,neg_add,neg_neg,spin_add,reflect_index]

omit [NeZero a] in
theorem project_flip (E : Set Plane) :
    project a b (mark (reflectIsometry '' E)) = project a b (mark E) := by
  have h (x : Plane) : reflectIsometry.symm x = reflectLinear x :=
    reflectIsometry.symm_apply_eq.mpr (reflect_twice x).symm
  funext x
  simp only [project,AddMonoidHom.coe_mk,ZeroHom.coe_mk,copies,mark_image,h,reflect_twice]
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem project_branch (i : Index a) (E : Set Plane) :
    project a b (mark (branch b i '' E)) = project a b (mark E) := by
  rcases i with ⟨i,_|_⟩
  · change project a b (mark ((spin (-high b i)).toIsometryEquiv '' E)) = _
    rw [← high_neg,project_rotation]
  have h : branch b (i,true) '' E = reflectIsometry '' ((spin (-high b i)).toIsometryEquiv '' E) :=
    by rw [image_image]; rfl
  rw [h,project_flip,← high_neg,project_rotation]

def turn (a : ℕ) [NeZero a] (j : Fin b) := (spin (low a j)).toIsometryEquiv

theorem project_turn (P : Set Plane) (j : Fin b) :
    project a b (mark (turn a j '' P)) = chart a j (mark P) := by
  have h (x : Plane) : (turn a j).symm x = spin (-low a j) x :=
    (spin (low a j)).symm_apply_eq.mpr (spin_spin_neg _ _).symm
  have he : mark (turn a j '' P) = (fun x => mark P (spin (-low a j) x)) := by
    funext x
    rw [mark_image,h]
  rw [he]; rfl

end RegularDissection.Blocks
