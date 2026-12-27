import RegularDissection.Parallel
import RegularDissection.Paint
import OddFour.Colour

/-! Finite common refinement of three colours per relative motion. -/
noncomputable section
open Pentagon Set
open scoped Classical
namespace RegularDissection.Blocks
variable {n : ℕ} [NeZero n] {g : Motion} {T : Set Plane} {B : ℝ}

private theorem shift_powers (g : Motion) (v : Plane) (h : ∀ x, g x = x+v)
    (k : ℕ) (x : Plane) : (g^k) x = x + k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',IsometryEquiv.mul_apply,h,ih,add_assoc,succ_nsmul]

theorem Parallel.three (hg : Parallel n g) (ht : PlaneRule (· ∈ T))
    (hb : ∀ x ∈ T, ‖x‖ ≤ B) :
    ∃ q : Fin 3 → Plane → Prop, (∀ i, PlaneRule (q i)) ∧ (∀ x, ∃ i, q i x) ∧
    ∀ i x, x ∈ T → q i x → q i (g x) → g x = x := by
  obtain ⟨k,hk,v,he⟩ := hg.translation
  have ret : ∃ s : ℕ, 0 < s ∧ ∀ x ∈ T, (g^s) x ∈ T → (g^s) x = x := by
    by_cases hv : v = 0
    · exact ⟨k,hk,fun x _ _ => by rw [he,hv,add_zero]⟩
    obtain ⟨l,hl⟩ := exists_nat_gt ((B+B)/‖v‖)
    have hp := norm_pos_iff.mpr hv
    have hl' : (B+B)/‖v‖ < (l+1 : ℕ) := hl.trans (by push_cast; linarith)
    rw [div_lt_iff₀ hp] at hl'
    refine ⟨k*(l+1),Nat.mul_pos hk (Nat.succ_pos _),?_⟩
    intro x hx hy
    have h := (norm_sub_le ((g^(k*(l+1))) x) x).trans (add_le_add (hb _ hy) (hb _ hx))
    rw [pow_mul,shift_powers _ _ he,add_sub_cancel_left,← Nat.cast_smul_eq_nsmul ℝ,
      norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
    exact (hl'.not_ge h).elim
  obtain ⟨s,hs,hr⟩ := ret
  have ha (t : ℕ) (z : ℂ) : complexToPlane ((PlaneRule.act g)^[t] z) = (g^t) (complexToPlane z) := by
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply',PlaneRule.act_apply,ih,pow_succ',IsometryEquiv.mul_apply]
  have hc (z : ℂ) (hz : complexToPlane z ∈ T) (h : complexToPlane ((PlaneRule.act g)^[s] z) ∈ T) :
      (PlaneRule.act g)^[s] z = z := by
    apply complexToPlane.injective
    rw [ha] at h ⊢
    exact hr _ hz h
  obtain ⟨p,hp,ho,hf⟩ := OddFour.three_colours_of_return (T := complexToPlane ⁻¹' T) ht
    (PlaneRule.flat g) hs hc
  refine ⟨fun i x => p i (complexToPlane.symm x),?_,fun x => ho _,?_⟩
  · intro i
    apply (hp i).congr
    intro z
    simp
  intro i x
  obtain ⟨z,rfl⟩ := complexToPlane.surjective x
  intro hz hx hy
  rw [LinearIsometryEquiv.symm_apply_apply] at hx
  simpa only [PlaneRule.act_apply] using congrArg complexToPlane (hf i z hz hx hy)

theorem Steps.palette {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b)
    (R : ℕ) (ht : PlaneRule (· ∈ T)) (hb : ∀ x ∈ T, ‖x‖ ≤ B) :
    ∃ s : Finset (Plane → Prop), (∀ x, ∃ q ∈ s, q x) ∧
      ∀ q ∈ s, PlaneRule q ∧ D.Apart R T q := by
  let I := D.Window R × Label a
  let f (i : I) := D.source i.1.val i.2
  have hf (i : I) : Parallel (a*b) (f i) := D.source_parallel _ _
  choose p hp hc hs using fun i : I × I => ((hf i.1).trans (hf i.2).symm).three ht hb
  let cell (c : I × I → Fin 3) (x : Plane) := ∀ i, p i (c i) x
  refine ⟨(finite_range cell).toFinset,?_,?_⟩
  · intro x
    choose c h using fun i => hc i x
    exact ⟨cell c,(finite_range cell).mem_toFinset.mpr ⟨c,rfl⟩,h⟩
  intro q h
  obtain ⟨c,rfl⟩ := (finite_range cell).mem_toFinset.mp h
  refine ⟨PlaneRule.every fun i => hp i (c i),?_⟩
  intro x hx h₁ y h₂ u v i j e
  let t : I × I := ((u,i),(v,j))
  have eq : ((f t.1).trans (f t.2).symm) x = y := by
    change (D.source v.val j).symm (D.source u.val i x) = y
    rw [e,IsometryEquiv.symm_apply_apply]
  exact (hs t _ x hx (h₁ t) (eq.symm ▸ h₂ t)).symm.trans eq

end RegularDissection.Blocks
