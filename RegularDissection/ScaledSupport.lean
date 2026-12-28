import RegularDissection.Scale
import RegularDissection.PolygonalRule

/-! Restoring the specified prototype rather than an unspecified witness.
A positive similarity carries both the closed set and its interior. -/
noncomputable section
open Set Filter Pentagon
open OddFour (vertex polygon polygon_closure_interior polygon_interior_nonempty)
namespace RegularDissection
variable {ι : Type*} [Fintype ι] {n : ℕ} {s : ℝ} {w : Weight}
  {f : ι → Plane ≃ᵢ Plane} {P : Set Plane}

theorem scaled_support (hn : 3 ≤ n) (hs : 0 < s) (ht : OddFour.Polygonal P)
    (hw : ∀ x, 0 < w x ↔ x ∈ P)
    (he : total f w =ᶠ[residual Plane] mark (enlarged n s)) :
    Dissects (polygon n) ((Homeomorph.smulOfNeZero s hs.ne').symm '' P)
      (fun i => normalized hs.ne' (f i)) := by
  let W : Weight := fun x => w (s • x)
  have hr : PlaneRule (· ∈ P) := by
    have h : PlaneRule (fun x => 0 < mark P x) := polygonal_rule ht
    exact h.congr fun x => by rw [mark_apply]; split <;> simp_all
  have hW : HasRule W := by
    change PlaneRule (fun x => 0 < w (s • x))
    exact (hr.scale s).congr fun x => (hw _).symm
  have h₁ : total (fun i => normalized hs.ne' (f i)) W =ᶠ[residual Plane] mark (polygon n) := by
    filter_upwards [residual_scale (p := fun y => total f w y = mark (enlarged n s) y)
      hs.ne' he] with x hx
    have e (i : ι) : W ((normalized hs.ne' (f i)).symm x) = w ((f i).symm (s • x)) := by
      change w (s • s⁻¹ • (f i).symm (s • x)) = _
      rw [smul_inv_smul₀ hs.ne']
    simp only [total,e]
    refine hx.trans ?_
    have hy : s • x ∈ enlarged n s ↔ x ∈ polygon n := by
      change s⁻¹ • s • x ∈ polygon n ↔ _
      rw [inv_smul_smul₀ hs.ne']
    rw [mark_apply,mark_apply]
    split <;> split <;> tauto
  have h₂ := weighted_dissection ((finite_range (vertex _)).isCompact_convexHull ℝ)
    (polygon_closure_interior hn) (polygon_interior_nonempty hn) hW h₁
  let e : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero s hs.ne'
  have h₃ : complexToPlane.symm ⁻¹' {z | 0 < W (complexToPlane z)} = e.symm '' P := by
    ext x
    rw [mem_preimage,mem_ofPred,LinearIsometryEquiv.apply_symm_apply]
    have hi : x ∈ e.symm '' P ↔ e x ∈ P := by
      constructor
      · rintro ⟨y,hy,rfl⟩
        rwa [e.apply_symm_apply]
      intro hx
      exact ⟨e x,hx,e.symm_apply_apply x⟩
    rw [hi]
    exact hw _
  rw [prototype,h₃,← Homeomorph.image_interior,← Homeomorph.image_closure,
    ht.closure_interior] at h₂
  exact h₂

end RegularDissection
