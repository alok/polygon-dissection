import RegularDissection.LatticePatch

/-! Filling complete columns and rows with straight bars. -/
namespace RegularDissection.Tri
open Set
variable {m n : ℕ} {f g : Height}

theorem panel_empty (m n : ℕ) (f : Height) : Layout m (panel n f f) := by
  have he : panel n f f = ∅ := by
    ext x
    simp only [panel,mem_ofPred_eq,notMem_empty,iff_false]
    omega
  rw [he]; exact .empty

theorem panel_zero (m : ℕ) (f g : Height) : Layout m (panel 0 f g) := by
  have he : panel 0 f g = ∅ := by
    ext x
    simp only [panel,Col,mem_ofPred_eq,notMem_empty,iff_false]
    omega
  rw [he]; exact .empty

theorem stack (m k : ℕ) (r : ℤ) :
    Layout m (panel 1 (fun _ => r) (fun _ => r + m*k)) := by
  induction k with
  | zero =>
    simpa only [Nat.cast_zero,mul_zero,add_zero] using panel_empty m 1 (fun _ => r)
  | succ k ih =>
    apply panel_split _ ih
    · have h := panel_shift (r+m*k) (Layout.bar (m := m))
      convert h using 2
      · funext x; simp
      funext x; push_cast; ring
    intro x _
    rw [Nat.cast_succ]
    constructor <;> nlinarith

theorem vertical (hm : 0 < m)
    (h : ∀ x, Col n x → f x ≤ g x ∧ f x ≡ g x [ZMOD m]) : Layout m (panel n f g) := by
  induction n with
  | zero => exact panel_zero _ _ _
  | succ n ih =>
    have hp : Layout m (panel n f g) :=
      ih fun x hx => h x (by unfold Col at *; omega)
    obtain ⟨hle,he⟩ := h n (by unfold Col; omega)
    obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp he
    have hk' : 0 ≤ k := by
      by_contra! hn
      have := mul_neg_of_pos_of_neg (show 0 < (m:ℤ) by omega) hn
      omega
    refine panel_append hp (stack m k.toNat (f n)) (fun _ _ => ⟨rfl,rfl⟩) ?_
    intro x hx
    have hz : x = 0 := by unfold Col at hx; omega
    simp only [hz,zero_add,Int.toNat_of_nonneg hk',hk,and_self]

theorem row (m : ℕ) : Layout m (panel m 0 (fun _ => 1)) := by
  have he : panel m 0 (fun _ => 1) = Neg.neg '' (cycle '' bar m) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨hx,hy⟩
      have h : y = 0 := by change (0:ℤ) ≤ y ∧ y < 1 at hy; omega
      refine ⟨(-x,0),⟨(0,x),⟨by unfold Col; norm_num,hx⟩,?_⟩,?_⟩ <;> simp [cycle,h]
    rintro ⟨_,⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩,h⟩
    have hz : u = 0 := by unfold Col at hu; omega
    subst u
    simp only [cycle,Prod.neg_mk,neg_zero,zero_sub,neg_neg,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨hv,by change 0 ≤ (0:ℤ) ∧ (0:ℤ) < 1; norm_num⟩
  rw [he]
  exact Layout.bar.cycle.neg

theorem rectangle (m k : ℕ) : Layout m (panel m 0 (fun _ => k)) := by
  induction k with
  | zero => simp only [Nat.cast_zero]; exact panel_empty m m 0
  | succ k ih =>
    apply panel_split _ ih
    · have h := panel_shift k (row m)
      simpa [add_comm] using h
    intro x _
    simp

end RegularDissection.Tri
