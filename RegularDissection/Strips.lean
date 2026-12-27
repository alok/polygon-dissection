import RegularDissection.Parallelogram

/-! Parallel strips in a parallelogram are genuine translates, with the
translation independent of its base point and second edge. -/
noncomputable section
open Set Pentagon

namespace RegularDissection
variable {t : ℕ}

/-- The `i`th translation in a finite progression with step `u`. -/
def translate (u : Plane) (i : Fin t) : Plane ≃ᵢ Plane :=
  IsometryEquiv.constVAdd ((i.val : ℝ) • u)

theorem translate_apply (u : Plane) (i : Fin t) (x : Plane) :
    translate u i x = (i.val : ℝ) • u + x := rfl

namespace Parallelogram

private theorem unit_intervals (ht : 0 < t) {x : ℝ} (h : x ∈ Icc (0 : ℝ) t) :
    ∃ i : Fin t, x ∈ Icc (i.val : ℝ) (i.val + 1) := by
  obtain ⟨hl,hu⟩ := h
  induction t with
  | zero => omega
  | succ t ih =>
    rw [Nat.cast_succ] at hu
    by_cases h : (t : ℝ) ≤ x
    · exact ⟨Fin.last t,h,hu⟩
    have ht' : 0 < t := by exact_mod_cast (hl.trans_lt (lt_of_not_ge h) : (0 : ℝ) < t)
    obtain ⟨i,hi⟩ := ih ht' (le_of_not_ge h)
    exact ⟨i.castSucc, hi⟩

private theorem edge_coord (p u v : Plane) (a b : ℝ) :
    planeSide p (p+v) (p + a • u + b • v) = a * planeDet v u := by
  simp only [planeSide, planeDet, plane_add_apply, plane_sub_apply, plane_smul_apply]
  ring

private theorem strip_coord (p u v : Plane) (i : Fin t) {x : Plane}
    (hx : x ∈ translate u i '' parallelogram p u v) :
    ∃ r ∈ Icc (i.val : ℝ) (i.val+1), ∃ b ∈ Icc (0 : ℝ) 1, p + r • u + b • v = x := by
  obtain ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩ := hx
  refine ⟨i.val + a, ⟨le_add_of_nonneg_right ha.1, add_le_add_right ha.2 _⟩, b,hb, ?_⟩
  rw [translate_apply, add_smul]
  abel

private theorem disjoint_strips (p : Plane) {u v : Plane} (h : planeDet u v ≠ 0)
    {i j : Fin t} (hij : i < j) :
    Disjoint (interior (translate u i '' parallelogram p u v))
      (interior (translate u j '' parallelogram p u v)) := by
  have hv : planeDet v u ≠ 0 := by
    rw [show planeDet v u = -planeDet u v by unfold planeDet; ring]
    exact neg_ne_zero.mpr h
  have hle : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  apply Set.disjoint_iff_inter_eq_empty.mpr
  by_contra hn
  have he : ∀ y, planeSide p (p+v) y = (j.val : ℝ) * planeDet v u := by
    refine side_constant (isOpen_interior.inter isOpen_interior) (ne_empty_iff_nonempty.mp hn) ?_
    intro x hx
    obtain ⟨a,ha,b,_,he⟩ := strip_coord p u v i (interior_subset hx.1)
    obtain ⟨c,hc,d,_,he'⟩ := strip_coord p u v j (interior_subset hx.2)
    have h₁ := edge_coord p u v a b
    have h₂ := edge_coord p u v c d
    rw [he] at h₁
    rw [he'] at h₂
    have hac := mul_right_cancel₀ hv (h₁.symm.trans h₂)
    rw [h₁, le_antisymm (ha.2.trans hle) (hac.symm ▸ hc.1 : (j.val : ℝ) ≤ a)]
  have hz := he p
  rw [planeSide_self_left] at hz
  have hj : 0 < (j.val : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
  exact mul_ne_zero hj.ne' hv hz.symm

theorem cut (p : Plane) {u v : Plane} (h : planeDet u v ≠ 0) (ht : 0 < t) :
    Dissects (parallelogram p ((t : ℝ) • u) v) (parallelogram p u v)
      (fun i : Fin t => translate u i) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨polygonal p h, Subset.antisymm ?_ ?_, ?_⟩
  · apply iUnion_subset
    intro i x hx
    obtain ⟨r,hr,b,hb,rfl⟩ := strip_coord p u v i hx
    have hi : (i.val : ℝ) + 1 ≤ t := by exact_mod_cast i.isLt
    refine ⟨r/t, ⟨div_nonneg ((Nat.cast_nonneg _).trans hr.1) ht'.le,
      (div_le_one ht').mpr (hr.2.trans hi)⟩, b,hb, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ ht'.ne']
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    have hh : a * (t : ℝ) ∈ Icc (0 : ℝ) t :=
      ⟨mul_nonneg ha.1 ht'.le, mul_le_of_le_one_left ht'.le ha.2⟩
    obtain ⟨i,h₀,h₁⟩ := unit_intervals ht hh
    refine mem_iUnion.mpr ⟨i, _, ⟨a*t-i.val, ⟨sub_nonneg.mpr h₀, by linarith⟩, b,hb,rfl⟩, ?_⟩
    rw [translate_apply]
    module
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h'|h'
    · exact disjoint_strips _ h h'
    · exact (disjoint_strips _ h h').symm

theorem strips (p : Plane) {u v : Plane} (h : planeDet u v ≠ 0) (ht : 0 < t) :
    Dissects (parallelogram p u v) (parallelogram p ((t : ℝ)⁻¹ • u) v)
      (fun i : Fin t => translate ((t : ℝ)⁻¹ • u) i) := by
  have h' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : planeDet ((t : ℝ)⁻¹ • u) v ≠ 0 := by
    rw [show planeDet ((t : ℝ)⁻¹ • u) v = (t : ℝ)⁻¹ * planeDet u v by
      simp only [planeDet, plane_smul_apply]; ring]
    exact mul_ne_zero (inv_ne_zero h') h
  simpa only [smul_inv_smul₀ h'] using cut p he ht

end Parallelogram
end RegularDissection
