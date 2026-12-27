import RegularDissection.Word

/-! The translations of bounded cost form an additive subgroup stable under rotation. -/
noncomputable section
open Set Pentagon
open scoped Fin.CommRing
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] {D : Steps a b} {u v : Plane}

def move (x : Plane) : Motion := IsometryEquiv.addRight x

@[simp] theorem move_apply (x p : Plane) : move x p = p + x := rfl

def Movable (D : Steps a b) (u : Plane) := ∃ c : ℝ, D.Runs c (move u)

namespace Movable

theorem zero : D.Movable 0 := by
  refine ⟨0,?_⟩
  have h : (spin (high b (0 : Fin a))).toIsometryEquiv = move 0 := by
    ext p : 1
    change spin (high b (0 : Fin a)) p = p+0
    simp
  rw [← h]; exact Runs.high_rotation _

theorem add (hu : D.Movable u) (hv : D.Movable v) : D.Movable (u+v) := by
  obtain ⟨c,hc⟩ := hu
  obtain ⟨e,he⟩ := hv
  have h : (move u).trans (move v) = move (u+v) := by
    ext p : 1; exact add_assoc p u v
  exact ⟨_,h ▸ hc.trans he⟩

theorem neg (hu : D.Movable u) : D.Movable (-u) := by
  obtain ⟨c,hc⟩ := hu
  refine ⟨‖u‖+c,add_nonneg (norm_nonneg _) hc.nonneg,?_,?_⟩
  · intro s d x hx
    exact hx.shift (u := -u) (by rw [norm_neg]; have := hc.nonneg; linarith)
  intro s d E he hs
  have hp : ∀ x ∈ move (-u) '' E, deep (a*b) s (d+c) x := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hs x hx).shift (u := -u) (by rw [norm_neg]; linarith)
  have ht := (hc.transport (rule_image he _) hp).symm
  rw [image_image] at ht
  simpa using ht

theorem sub (hu : D.Movable u) (hv : D.Movable v) : D.Movable (u-v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem smul (hu : D.Movable u) (k : ℕ) : D.Movable (k • u) := by
  induction k with
  | zero => rw [zero_smul]; exact zero
  | succ k ih => rw [succ_nsmul]; exact ih.add hu

theorem turn (hu : D.Movable u) : D.Movable (spin (1 : Fin (a*b)) u) := by
  obtain ⟨c,hc⟩ := hu
  have h : (D.G.symm.trans (move u)).trans D.G = move (spin (1 : Fin (a*b)) u) := by
    ext p : 1
    change D.G (D.G.symm p + u) = _
    rw [D.G_apply,add_right_comm,map_add,move_apply]
    exact congrArg (· + spin (1 : Fin (a*b)) u) (D.G.apply_symm_apply p)
  exact ⟨_,h ▸ (Runs.back.trans hc).trans Runs.go⟩

theorem rotate (hu : D.Movable u) (i : Fin (a*b)) : D.Movable (spin i u) := by
  suffices h : ∀ k : ℕ, D.Movable (spin (k : Fin (a*b)) u) by
    simpa only [Fin.cast_val_eq_self] using h i.val
  intro k
  induction k with
  | zero => simpa using hu
  | succ k ih => rw [Nat.cast_succ,add_comm,spin_add]; exact ih.turn

end Movable
end RegularDissection.Blocks.Steps
