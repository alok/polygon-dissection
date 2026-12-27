import RegularDissection.Divisors
import RegularDissection.Polygon
import Mathlib.Topology.Baire.Lemmas

/-! Nonnegative multiplicities can be added before the prototype is formed.
An identity on a residual set forces every individual summand to be zero or one
on those tests. Only the support of the prototype needs a polygonal rule. -/

noncomputable section
open Set Pentagon Filter
open OddFour (Rule polygon alpha polygon_interior_nonempty polygon_closure_interior vertex)
open scoped Classical

namespace RegularDissection

abbrev Weight := Plane → ℕ

def mark (s : Set Plane) : Weight := s.indicator (fun _ => 1)

@[simp] theorem mark_apply (s : Set Plane) (x : Plane) :
    mark s x = if x ∈ s then 1 else 0 := indicator_apply _ _ _

theorem mark_le_one (s : Set Plane) (x : Plane) : mark s x ≤ 1 := by
  rw [mark_apply]
  split <;> decide

/-- A positive value is detected by a finite Boolean combination of affine tests. -/
def HasRule (w : Weight) := Rule (fun z => 0 < w (complexToPlane z))

namespace HasRule
variable {p q : Weight}

theorem mark {s : Set Plane} (h : Rule (fun z => complexToPlane z ∈ s)) :
    HasRule (RegularDissection.mark s) := h.congr fun z => by
    rw [mark_apply]; split <;> simp_all

theorem add (hp : HasRule p) (hq : HasRule q) : HasRule (p+q) :=
  (Rule.either hp hq).congr fun z => by simp only [Pi.add_apply]; omega

theorem sum {ι : Type*} [Fintype ι] {w : ι → Weight} (h : ∀ i, HasRule (w i)) :
    HasRule (∑ i, w i) := by
  apply (Rule.some_index (p := fun i z => 0 < w i (complexToPlane z)) h).congr
  intro z
  rw [Finset.sum_apply]
  simp [Finset.sum_pos_iff_of_nonneg]

end HasRule

theorem residual_move {p : Plane → Prop} (g : Plane ≃ᵢ Plane)
    (h : ∀ᶠ x in residual Plane, p x) : ∀ᶠ x in residual Plane, p (g x) := by
  obtain ⟨U,ho,hd,hU⟩ := eventually_residual.mp h
  exact eventually_residual.mpr ⟨g ⁻¹' U, ho.preimage g.continuous,
    hd.preimage g.toHomeomorph.isOpenMap, fun x hx => hU _ hx⟩

variable {ι : Type*} [Fintype ι] {n k : ℕ} {w : Weight} {T : Set Plane}

/-- Count the total weight of inverse images. -/
def total (f : ι → (Plane ≃ᵢ Plane)) (p : Weight) : Weight :=
  fun x => ∑ i, p ((f i).symm x)

theorem weighted_dissection {f : ι → (Plane ≃ᵢ Plane)}
    (ht : IsCompact T) (hreg : closure (interior T) = T) (hne : (interior T).Nonempty)
    (hw : HasRule w) (h : total f w =ᶠ[residual Plane] mark T) :
    Dissects T (prototype {z | 0 < w (complexToPlane z)}) f := by
  refine dissection_of_rule ht hreg hne hw
    (dense_of_mem_residual (s := {x | total f w x = mark T x}) h) ?_
  intro x hx
  change total f w x = mark T x at hx
  change hits f _ x = mark T x
  rw [← hx, hits, ← Nat.cast_id (Finset.card _), ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : w ((f i).symm x) ≤ 1 :=
    (Finset.single_le_sum (f := fun j => w ((f j).symm x))
      (fun j _ => Nat.zero_le _) hi).trans (hx.le.trans (mark_le_one T x))
  simp only [mem_ofPred_eq, LinearIsometryEquiv.apply_symm_apply]
  split <;> omega

theorem weighted_frame {f : ι → (Plane ≃ᵢ Plane)} (hn : 3 ≤ n) (hw : HasRule w)
    (h : total f w =ᶠ[residual Plane] mark (Fan.frame n))
    (hk : Fintype.card ι = k) : CanDissect n k := by
  let g := (linearRotate (-alpha n)).toIsometryEquiv.toHomeomorph
  have hi : interior (Fan.frame n) = g '' interior (polygon n) :=
    (g.image_interior (polygon n)).symm
  have hc : closure (interior (Fan.frame n)) = Fan.frame n := by
    rw [hi, ← Homeomorph.image_closure, polygon_closure_interior hn]
    rfl
  have he : (interior (Fan.frame n)).Nonempty := hi ▸ (polygon_interior_nonempty hn).image g
  have ht : IsCompact (Fan.frame n) :=
    ((finite_range (vertex n)).isCompact_convexHull ℝ).image g.continuous
  exact from_frame (weighted_dissection ht hc he hw h) hk

end RegularDissection
