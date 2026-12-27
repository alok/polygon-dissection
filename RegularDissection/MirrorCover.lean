import RegularDissection.MirrorPartition

/-! The same list of motions works for every offset and both end lengths.
The integer row height is also the number of translated prototypes. -/
noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.MirrorRows

def copies (G : Grid) (m : ℕ) (i : Bool × Fin m) :=
  (translate G.u i.2).trans (if i.1 then reflectIsometry else IsometryEquiv.refl Plane)

theorem images (G : Grid) (m : ℕ) (p : Weight) (x : Plane) :
    total (copies G m) p x =
      total (@translate m G.u) p x + total (@translate m G.u) p (reflectIsometry x) := by
  rw [total,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  have hr : reflectIsometry.symm x = reflectIsometry x :=
    reflectIsometry.symm_apply_eq.mpr (reflectIsometry_involutive x).symm
  change total (@translate m G.u) p x + total (@translate m G.u) p (reflectIsometry.symm x) = _
  rw [hr]

theorem coverage (G : Grid) {l r : ℝ} {m : ℕ} (hl : l ≤ 0) (hr : (m:ℝ) ≤ r) (hm : 0 < m)
    (hs : ∀ x, G.p (reflectIsometry x) = G.q x ∧ G.q (reflectIsometry x) = G.p x) :
    total (copies G m) (piece G l r m) =ᶠ[residual Plane] mark (G.region (zone l r m)) := by
  filter_upwards [G.different] with x hx
  rw [images,piece_count,piece_count,(hs x).1,(hs x).2,partition hl hr hm hx]
  rw [mark_apply]
  rfl

theorem tile (G : Grid) {l r : ℝ} {m : ℕ} (hl : l ≤ 0) (hr : (m:ℝ) ≤ r) (hm : 0 < m)
    (hs : ∀ x, G.p (reflectIsometry x) = G.q x ∧ G.q (reflectIsometry x) = G.p x)
    {T : Set Plane} (ht : IsCompact T) (hc : closure (interior T) = T)
    (hn : (interior T).Nonempty) (he : T = G.region (zone l r m)) :
    ∃ P, Dissects T P (copies G m) := by
  subst T
  exact ⟨_,weighted_dissection ht hc hn (piece_rule G l r m (by exact_mod_cast hm))
    (coverage G hl hr hm hs)⟩

end RegularDissection.MirrorRows
