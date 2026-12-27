import RegularDissection.RayBars
import RegularDissection.RayCornerIndex

/-! Every row starts at the right edge. Every column starts at the top.
They meet at exactly the points that require both rotational orbits. -/
noncomputable section
open Pentagon Set
namespace RegularDissection.Tri
variable {n s : ℕ} {A : Plane} {F : Point → Weight} {b : Bool}

theorem Grid.cap [NeZero n] (h : Grid n A b F) (hA : reflectLinear A = -A) (s : ℕ) :
    Pack n s A F (Tri.cap s) := by
  apply Pack.of_index _ (cap_inj s) (cap_range s)
  have h₁ := Fits.sum fun j : Fin s => h.left.start s (h.rule (rootL j))
  have h₂ := Fits.sum fun i : Fin s => (h.up.neg hA).start s (h.rule (rootU i))
  have he (i j : Fin s) : step (rootL j) (-1,0) i = middle i j := by
    simp [step,rootL,middle]; omega
  have he' (i j : Fin s) : step (rootU i) (-(0,1)) j = middle i j := by
    simp [step,rootU,middle]; omega
  simp_rw [he] at h₁
  simp_rw [he'] at h₂
  rw [Finset.sum_add_distrib,Finset.sum_comm (f := fun j i => face n b (F (middle i j)))] at h₁
  rw [Finset.sum_add_distrib] at h₂
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [capPoint]
  convert h₁.add h₂ using 1
  rw [add_add_add_comm,← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib,face_pair]
  abel

theorem cycle_inj : Function.Injective cycle := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [cycle,Prod.mk.injEq] at h
  simp only [Prod.mk.injEq]; omega

theorem Grid.row [NeZero n] (h : Grid n A b F) (hA : reflectLinear A = -A) (s : ℕ) :
    Pack n s A F (panel (s+2) 0 (fun _ => 1)) := by
  have he : panel (s+2) 0 (fun _ => 1) = Neg.neg '' (Tri.cycle '' Tri.bar (s+2)) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨hx,hy⟩
      have hz : y = 0 := by change (0:ℤ) ≤ y ∧ y < 1 at hy; omega
      refine ⟨(-x,0),⟨(0,x),⟨by unfold Col; norm_num,hx⟩,?_⟩,?_⟩ <;> simp [Tri.cycle,hz]
    rintro ⟨_,⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩,h⟩
    have hz : u = 0 := by unfold Col at hu; omega
    subst u
    simp only [Tri.cycle,Prod.neg_mk,neg_zero,zero_sub,neg_neg,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨hv,by change 0 ≤ (0:ℤ) ∧ (0:ℤ) < 1; norm_num⟩
  rw [he]
  exact Pack.image _ neg_injective (Pack.image _ cycle_inj ((h.neg hA).cycle.bar hA s))

theorem Grid.corner [NeZero n] (h : Grid n A b F) (hA : reflectLinear A = -A) (s : ℕ) :
    Pack n s A F (Tri.corner (s+2)) := by
  obtain ⟨he,hd⟩ := decompose_corner s
  rw [he]
  exact (h.row hA s).union (h.cap hA s) hd

end RegularDissection.Tri
