import RegularDissection.RayCorner

/-! A layout yields one family of motions for the whole grid, with no
change of the motions when translating or reorienting a patch. -/
noncomputable section
open Pentagon Set
namespace RegularDissection.Tri
variable {n s : ℕ} {A : Plane} {F : Point → Weight} {b : Bool} {S : Set Point}

theorem Layout.pack [NeZero n] (h : Layout (s+2) S) (hA : reflectLinear A = -A)
    (hg : Grid n A b F) : Pack n s A F S := by
  induction h generalizing b F with
  | empty => exact .empty
  | bar => exact hg.bar hA s
  | corner => exact hg.corner hA s
  | union _ _ hd ih ih' => exact (ih hg).union (ih' hg) hd
  | shift _ v ih => exact Pack.image _ (add_right_injective v) (ih (hg.shift v))
  | cycle _ ih => exact Pack.image _ cycle_inj (ih hg.cycle)
  | swap _ ih =>
    have he : Function.Injective Tri.swap := by
      rintro ⟨x,y⟩ ⟨u,v⟩ h
      simp only [Tri.swap,Prod.mk.injEq] at h
      simp only [Prod.mk.injEq]; omega
    exact Pack.image _ he (ih hg.swap)
  | neg _ ih => exact Pack.image _ neg_injective (ih (hg.neg hA))

theorem Layout.finite [NeZero n] (h : Layout (s+2) S) (hA : reflectLinear A = -A)
    (hg : Grid n A b F) : S.Finite := by
  obtain ⟨t,rfl,_⟩ := h.pack hA hg
  exact t.finite_toSet

theorem Layout.tile [NeZero n] (h : Layout (s+2) S) (hA : reflectLinear A = -A)
    (hg : Grid n A b F) {t : Finset Point} (ht : ↑t = S) :
    OrbitTiling n (rays n s A) (∑ x ∈ t, F x) := (h.pack hA hg).orbit ht

end RegularDissection.Tri
