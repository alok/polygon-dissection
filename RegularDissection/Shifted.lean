import RegularDissection.Offsets

/-! After each endpoint has been shifted inward, a long translation or
a G-edge can be replaced by a path of the prescribed depth. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Blocks.Steps
variable {a b N L : ℕ} [NeZero a] [NeZero b] {D : Steps a b} {c s d : ℝ}
    {E : Set Plane}

def inward {n : ℕ} (N L : ℕ) (i : Option (Fin n)) := move (L • offset N i)

def jump {n : ℕ} (N L k : ℕ) (i j : Option (Fin n)) :=
  move (L • (k • (offset N i - offset N j)))

theorem Margins.shifted_translation (h : D.Margins N c) (k : ℕ)
    (i j l m : Option (Fin (a*b))) (he : PlaneRule (· ∈ E))
    (hs : ∀ x ∈ E, deep (a*b) s (d+3*c+‖D.v‖) (inward N L l x))
    (ht : ∀ x ∈ E, deep (a*b) s (d+3*c+‖D.v‖) (inward N L m (jump N L k i j x))) :
    D.Linked s d (inward N L l '' E) (inward N L m '' (jump N L k i j '' E)) := by
  let w := L • (k • (offset N i - offset N j) + (offset N m - offset N l))
  have eq (x : Plane) : inward N L m (jump N L k i j x) = inward N L l x + w := by
    simp only [inward,jump,move_apply,w,smul_add,smul_sub]
    abel
  have hh : inward N L m '' (jump N L k i j '' E) = move w '' (inward N L l '' E) := by
    rw [image_image,image_image]
    exact congrArg (fun f => f '' E) (funext eq)
  rw [hh]
  apply h.between i j m l k L (rule_image he _)
  rintro _ ⟨x,hx,rfl⟩
  have hd := le_add_of_nonneg_right (a := d+3*c) (norm_nonneg D.v)
  exact ⟨(hs _ hx).mono hd,by rw [← eq]; exact (ht _ hx).mono hd⟩

theorem Margins.shifted_edge (h : D.Margins N c)
    (l m : Option (Fin (a*b))) (he : PlaneRule (· ∈ E))
    (hs : ∀ x ∈ E, deep (a*b) s (d+3*c+‖D.v‖) (inward N L l x))
    (ht : ∀ x ∈ E, deep (a*b) s (d+3*c+‖D.v‖) (inward N L m (D.G x))) :
    D.Linked s d (inward N L l '' E) (inward N L m '' (D.G '' E)) := by
  let j := l.map ((1 : Fin (a*b)) + ·)
  let w := L • (offset N m - offset N j)
  have eq (x : Plane) : inward N L m (D.G x) = D.G (inward N L l x) + w := by
    change D.G x + L • offset N m = D.G (x + L • offset N l) + _
    rw [G_apply,G_apply,add_right_comm x, map_add (spin _) (x + D.v), map_nsmul,offset_spin]
    unfold w j
    rw [smul_sub]
    abel
  have h₁ : D.Linked s d (inward N L l '' E) (D.G '' (inward N L l '' E)) := by
    apply Runs.go.transport (rule_image he _)
    rintro _ ⟨x,hx,rfl⟩
    exact (hs x hx).mono (by linarith [h.nonneg])
  apply h₁.trans
  have hh : inward N L m '' (D.G '' E) = move w '' (D.G '' (inward N L l '' E)) := by
    rw [image_image,image_image,image_image]
    exact congrArg (fun f => f '' E) (funext eq)
  rw [hh]
  apply Reach.smul (Runs.reach (h.runs m j)) L (rule_image (rule_image he _) _)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨Runs.go.depth ((hs x hx).mono (by linarith [h.nonneg])),?_⟩
  rw [← eq]
  exact (ht x hx).mono (by linarith [h.nonneg,norm_nonneg D.v])

end RegularDissection.Blocks.Steps
