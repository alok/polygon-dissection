import RegularDissection.AllColours
import RegularDissection.AffineTests
import OddFour.Circles

/-! Work with a large copy, then conjugate the isometries to the unit polygon. -/
noncomputable section
open Pentagon Filter Set
open scoped Classical
open OddFour (Rule Flat polygon alpha polygon_interior_nonempty polygon_closure_interior vertex)
namespace RegularDissection
open Blocks
variable {n : ℕ} {s : ℝ}

theorem PlaneRule.scale {p : Plane → Prop} (h : PlaneRule p) (s : ℝ) :
    PlaneRule fun x => p (s • x) := by
  apply (Rule.comp h (Flat.id.smul s)).congr
  intro z
  rw [map_smul]

theorem polygon_rule (hn : 3 ≤ n) : PlaneRule (· ∈ polygon n) := by
  let _ : NeZero n := ⟨by omega⟩
  have h : PlaneRule (· ∈ Fan.triangle n) := by
    apply PlaneRule.congr (p := fun x => x 0 ≤ Fan.right n ∧
      Fan.right n * x 1 ≤ Fan.height n * x 0 ∧ -(Fan.right n * x 1) ≤ Fan.height n * x 0)
      _ (fun x => (Fan.mem_triangle hn x).symm)
    have hp := Coordinate.x.le (Coordinate.const (Fan.right n))
    have hq := (Coordinate.y.scale (Fan.right n)).le (Coordinate.x.scale (Fan.height n))
    have hr := (Coordinate.y.scale (-Fan.right n)).le (Coordinate.x.scale (Fan.height n))
    exact (hp.both (hq.both hr)).congr fun z => by simp only [neg_mul]
  let e := (linearRotate (-alpha n)).toIsometryEquiv
  let f (i : Fin n) := (spin i).toIsometryEquiv
  have ht : PlaneRule (fun x => ∃ i : Fin n, (f i).symm x ∈ Fan.triangle n) :=
    PlaneRule.some fun i => h.comp (f i).symm
  apply (ht.comp e).congr
  intro x
  have hx : x ∈ polygon n ↔ e x ∈ Fan.frame n := (e.injective.mem_set_image).symm
  rw [hx,← (Fan.dissect hn).2.1,mem_iUnion]
  apply exists_congr
  intro i
  refine ⟨fun h => ⟨_,h,(f i).apply_symm_apply _⟩,?_⟩
  rintro ⟨y,h,e'⟩
  change f i y = e x at e'
  rwa [← e',IsometryEquiv.symm_apply_apply]

def enlarged (n : ℕ) (s : ℝ) : Set Plane := {x | s⁻¹ • x ∈ polygon n}

theorem enlarged_rule (hn : 3 ≤ n) (s : ℝ) : PlaneRule (· ∈ enlarged n s) :=
  (polygon_rule hn).scale _

theorem enlarged_bound (hs : 0 < s) (x : Plane) (h : x ∈ enlarged n s) : ‖x‖ ≤ s := by
  obtain ⟨z,hz⟩ := complexToPlane.surjective (s⁻¹ • x)
  have ht : z ∈ OddFour.body n := by change complexToPlane z ∈ polygon n; rw [hz]; exact h
  have he : x = s • complexToPlane z := by rw [hz,smul_inv_smul₀ hs.ne']
  rw [he,norm_smul,Real.norm_of_nonneg hs.le,LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_right hs.le (OddFour.body_size ht)

theorem residual_scale {p : Plane → Prop} (hs : s ≠ 0) (h : ∀ᶠ x in residual Plane, p x) :
    ∀ᶠ x in residual Plane, p (s • x) := by
  let e : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero s hs
  obtain ⟨U,ho,hd,hU⟩ := eventually_residual.mp h
  exact eventually_residual.mpr ⟨e ⁻¹' U,ho.preimage e.continuous,hd.preimage e.isOpenMap,
    fun x hx => hU _ hx⟩

def normalized (hs : s ≠ 0) (g : Motion) : Motion where
  toFun x := s⁻¹ • g (s • x)
  invFun x := s⁻¹ • g.symm (s • x)
  left_inv := by intro x; simp [smul_inv_smul₀ hs,inv_smul_smul₀ hs]
  right_inv := by intro x; simp [smul_inv_smul₀ hs,inv_smul_smul₀ hs]
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (s⁻¹ • g (s • x)) (s⁻¹ • g (s • y)) = _
    rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm,g.dist_eq,dist_eq_norm,
      ← smul_sub,norm_smul,norm_inv,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hs),dist_eq_norm]

theorem Blocks.Steps.on_polygon {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b)
    {R : ℕ} {E : Set Plane} (hs : 0 < s) (hR : D.Radius R)
    (he : PlaneRule (· ∈ E))
    (hg : ∀ᶠ p in residual Plane, D.Good R (enlarged (a*b) s) E p) :
    CanDissect (a*b) (4*a) := by
  have hn : 3 ≤ a*b := D.layers.trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))
  obtain ⟨F,hf,h⟩ := D.repair hR (enlarged_rule hn s) (enlarged_bound hs) he hg
  let f (t : Label a) := (normalized hs.ne' (D.slot t)).symm
  let Q := {x : Plane | s • x ∈ F}
  have hq : HasRule (mark Q) := HasRule.mark (hf.scale s)
  have ht : total f (mark Q) =ᶠ[residual Plane] mark (polygon (a*b)) := by
    filter_upwards [residual_scale hs.ne' (p := fun x => D.count F x = mark (enlarged (a*b) s) x) h]
      with x hx
    rw [D.count_total,total] at hx
    change (∑ i, mark Q (s⁻¹ • D.slot i (s • x))) = _
    have h₁ (p : Plane) : mark Q (s⁻¹ • p) = mark F p := by
      have hm : s⁻¹ • p ∈ Q ↔ p ∈ F := by
        change s • s⁻¹ • p ∈ F ↔ _
        rw [smul_inv_smul₀ hs.ne']
      rw [mark_apply,mark_apply]; exact if_congr hm rfl rfl
    have h₂ : s • x ∈ enlarged (a*b) s ↔ x ∈ polygon (a*b) := by
      change s⁻¹ • s • x ∈ polygon (a*b) ↔ _
      rw [inv_smul_smul₀ hs.ne']
    simp only [h₁]
    exact hx.trans (by rw [mark_apply,mark_apply]; exact if_congr h₂ rfl rfl)
  exact (weighted_dissection ((finite_range (vertex _)).isCompact_convexHull ℝ)
    (polygon_closure_interior hn) (polygon_interior_nonempty hn) hq ht).canDissect
      (by simp only [Label,Index,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]; ring)

end RegularDissection
