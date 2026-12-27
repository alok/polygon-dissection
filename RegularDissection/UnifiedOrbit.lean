import RegularDissection.UnifiedFamily

/-! Local choices can depend on the region. The list F alone remains
fixed. Distinct regions are added before taking the regular closed prototype. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Unified
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    {a b : ℕ} {F : ι → Motion} {G : κ → Motion} {p : Weight}

def full (a : ℕ) (F : ι → Motion) := family a F (fun j : Empty => j.elim)
def anchored (a : ℕ) (F : ι → Motion) := family a F (fun _ : Unit => IsometryEquiv.refl Plane)

theorem full_total (a : ℕ) (F : ι → Motion) (w : Weight) :
    total (full a F) w = dihedralSum a (total F w) := by
  rw [full,family_total]
  have he : rotations a (total (fun j : Empty => j.elim) w) = 0 := by
    funext x
    simp [rotations,total]
  rw [he,add_zero]

theorem anchored_total (a : ℕ) (F : ι → Motion) (w : Weight) :
    total (anchored a F) w = dihedralSum a (total F w) + rotations a w := by
  rw [anchored,family_total]
  have he : total (fun _ : Unit => IsometryEquiv.refl Plane) w = w := by
    funext x
    rw [total,Fintype.sum_unique]
    rfl
  rw [he]

theorem full_tile (a : ℕ) (F : ι → Motion) (hp : HasRule p) :
    OrbitTiling a (full a F) (total F p) :=
  ⟨p,hp,EventuallyEq.of_eq (full_total _ _ _)⟩

def pair (i j : Fin a) (p : Weight) := turn i p + reflect (turn j p)

theorem anchored_tile [NeZero a] (F : ι → Motion) (hp : HasRule p) (i j : Fin a) :
    OrbitTiling a (anchored a F) (p + total F (pair i j p)) := by
  refine ⟨pair i j p,(hp.turn i).add (hp.turn j).reflect,EventuallyEq.of_eq ?_⟩
  have he : rotations a (pair i j p) = dihedralSum a p := by
    rw [pair,rotations_add,reflect_turn,rotations_turn,rotations_turn,dihedralSum]
  rw [anchored_total,he,dihedralSum_add,add_comm]

theorem join [NeZero a] [NeZero b] {q : τ → Weight} (hn : 3 ≤ a*b)
    (ht : ∀ t, OrbitTiling a (family a F G) (q t))
    (he : (∑ t, q t) =ᶠ[residual Plane] layers a b (mark (Fan.half (a*b)))) :
    CanDissect (a*b) (a * (2 * Fintype.card ι + Fintype.card κ)) := by
  convert complete hn ((OrbitTiling.sum ht).congr he) using 1
  simp; ring

end RegularDissection.Unified
