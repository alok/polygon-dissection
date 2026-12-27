import RegularDissection.Edges
import RegularDissection.Rings
import RegularDissection.Strips

/-! Turn each radial layer so its first edge is vertical. Cut all the
parallelograms by the same translations, then assemble equal-index strips. -/

noncomputable section
open Set Pentagon

namespace RegularDissection

variable {ι κ J : Type*} {T : Set Plane}

theorem Tiling.rows [Fintype J] [Nonempty J] {q p : J → Set Plane}
    {f : κ → (Plane ≃ᵢ Plane)} {g : ι → (Plane ≃ᵢ Plane)}
    (h : Tiling T (fun ij : ι × J => g ij.1 '' q ij.2))
    (d : ∀ j, Dissects (q j) (p j) f) :
    Dissects T (⋃ j, p j) (fun ik : ι × κ => (f ik.2).trans (g ik.1)) := by
  let e : (ι × κ) × J ≃ (ι × J) × κ :=
    ⟨fun v => ((v.1.1,v.2),v.1.2), fun v => ((v.1.1,v.2),v.1.2),
      fun _ => rfl, fun _ => rfl⟩
  have r := h.refine (q := fun ij k => (f k).trans (g ij.1) '' p ij.2)
    (fun ij => ((d ij.2).move (g ij.1)).tiling)
  exact Tiling.assemble (fun j => (d j).1) (r.reindex e)

variable {n a t : ℕ}

theorem Tiling.shift [NeZero n] {p : J → Set Plane}
    (h : Tiling T (fun ij : Fin n × J => spin ij.1 '' p ij.2)) (w : J → Fin n) :
    Tiling T (fun ij : Fin n × J => (spin ij.1).toIsometryEquiv '' (spin (-w ij.2) '' p ij.2)) := by
  let e : Fin n × J ≃ Fin n × J :=
    ⟨fun ij => (ij.1 - w ij.2,ij.2), fun ij => (ij.1 + w ij.2,ij.2),
      by rintro ⟨i,j⟩; simp, by rintro ⟨i,j⟩; simp⟩
  convert h.reindex e using 1
  funext ⟨i,j⟩
  change spin i '' (spin (-w j) '' p j) = spin (i - w j) '' p j
  rw [image_image, sub_eq_add_neg]
  simp_rw [spin_add]

def row (u : Plane) (ij : Fin n × Fin t) : Plane ≃ᵢ Plane :=
  (translate u ij.2).trans (spin ij.1).toIsometryEquiv

namespace Radii
open Fan

theorem rows (ha : 2 ≤ a) (ht : 0 < t) :
    ∃ P, Dissects (frame (2*a)) P (@row (2*a) t ((t : ℝ)⁻¹ • vertical (2*a))) := by
  let _ : NeZero (2*a) := ⟨by omega⟩
  let _ : NeZero (a-1) := ⟨by omega⟩
  choose w hw using common_edge ha
  let q (j : Fin (a-1)) := spin (-w j) '' rhombus (2*a) j.val
  have cut (j : Fin (a-1)) : ∃ p, Dissects (q j) p
      (fun k : Fin t => translate ((t : ℝ)⁻¹ • vertical (2*a)) k) := by
    have h := area ha (show j.val + 2 ≤ a by omega)
    rw [← det_spin (-w j), hw, spin_neg_spin] at h
    unfold q rhombus
    rw [Parallelogram.image, hw, spin_neg_spin]
    exact ⟨_, Parallelogram.strips _ h ht⟩
  choose p hp using cut
  have r : Tiling (frame (2*a)) (fun ij : Fin (2*a) × Fin (a-1) =>
      (spin ij.1).toIsometryEquiv '' q ij.2) :=
    Tiling.shift (p := fun j : Fin (a-1) => rhombus (2*a) j.val) (rings ha) w
  refine ⟨⋃ j, p j, ?_⟩
  exact Tiling.rows (g := fun i : Fin (2*a) => (spin i).toIsometryEquiv)
    (f := fun k : Fin t => translate ((t : ℝ)⁻¹ • vertical (2*a)) k) (q := q) (p := p) r hp

end Radii
end RegularDissection
