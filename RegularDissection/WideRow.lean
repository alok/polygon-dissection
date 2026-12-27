import RegularDissection.WideTriangle

/-! Horizontal rows with a periodic selection rule. Only the part of
the rule on one column needs a finite affine description. -/
noncomputable section
open Set
namespace RegularDissection.Bands

variable {m : ℕ} {S D : Set XY}

theorem Paved.row (m : ℕ) (he : east ∈ D) (hs : Shape (zone 0 1 ∩ S))
    (hi : ∀ p : XY, ∀ k : ℕ, p + k • east ∈ S ↔ p ∈ S) :
    Paved m D (zone 0 m ∩ S) := by
  have hx (p : XY) (k : ℕ) : (p+k • east).1 = p.1+k := by simp [east]
  refine .bar he hs ?_ ?_ ?_
  · rintro p ⟨⟨hl,hr⟩,hp⟩ i
    refine ⟨?_,(hi _ _).mpr hp⟩
    rw [zone,mem_ofPred_eq,hx]
    have hu : (i.val:ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    exact ⟨add_nonneg hl (Nat.cast_nonneg _),by linarith⟩
  · rintro p ⟨hz,hp⟩
    obtain ⟨i,hu,q,hq,j,rfl⟩ := cell_repr hz
    have hr : cell 0 q j + i • east = cell i q j := by rw [cell_east,zero_add]
    have hh := cell_range (i := 0) hq j
    simp only [Nat.cast_zero,zero_add] at hh
    exact ⟨_,⟨hh,(hi _ _).mp (hr.symm ▸ hp)⟩,⟨i,hu⟩,hr⟩
  rintro p ⟨⟨hp,hp'⟩,_⟩ q ⟨⟨hq,hq'⟩,_⟩ i j hh
  have hf := congrArg Prod.fst hh
  rw [hx,hx] at hf
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h|h|h
  · have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    linarith
  · exact h
  have : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
  linarith

theorem Paved.rows {N : ℕ} (he : east ∈ D) (hs : Shape (zone 0 1 ∩ S))
    (hi : ∀ p : XY, ∀ k : ℕ, p + k • east ∈ S ↔ p ∈ S)
    (hm : m ∣ N) : Paved m D (zone 0 N ∩ S) := by
  obtain ⟨k,rfl⟩ := hm
  induction k with
  | zero =>
    have h : zone 0 (↑(m*0:ℕ)) ∩ S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have := hp.1.1.trans_lt hp.1.2
      simp at this
    rw [h]; exact .empty
  | succ k ih =>
    let a := m*k
    have hh : (·+a • east) '' (zone 0 m ∩ S) = zone a (a+m) ∩ S := by
      ext p
      constructor
      · rintro ⟨q,⟨⟨hl,hu⟩,hq⟩,rfl⟩
        exact ⟨by simp only [zone,mem_ofPred_eq,east,Prod.fst_add,Prod.smul_fst]; simp; grind,
          (hi q a).mpr hq⟩
      rintro ⟨⟨hl,hu⟩,hp⟩
      refine ⟨p-a • east,⟨?_,(hi _ a).mp (by simpa using hp)⟩,sub_add_cancel _ _⟩
      simp [zone,east]
      grind
    have hr := (Paved.row m he hs hi).translate (a • east)
    rw [hh] at hr
    have hu : zone 0 (↑(m*(k+1):ℕ)) ∩ S = zone 0 a ∩ S ∪ zone a (a+m) ∩ S := by
      rw [Nat.mul_succ,Nat.cast_add]
      ext p
      have hl : (0:ℝ) ≤ a := Nat.cast_nonneg _
      have hx : (0:ℝ) ≤ m := Nat.cast_nonneg _
      simp only [zone,mem_inter_iff,mem_union,mem_ofPred_eq]
      change (0 ≤ p.1 ∧ p.1 < (a:ℝ)+m) ∧ p ∈ S ↔ _
      grind
    rw [hu]
    exact ih.union hr (disjoint_left.mpr fun _ hx hy => (not_le.mpr hx.1.2) hy.1.1)

end RegularDissection.Bands
