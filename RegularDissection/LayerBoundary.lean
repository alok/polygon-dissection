import RegularDissection.Layers

/-! Count a finite cut in both orientations. Each step index defines
a permutation, so it takes as many vertices out as it brings in. -/
open Set SimpleGraph OddFour.Copies

namespace RegularDissection.Matching.Layers
variable {A ι : Type*} [AddCommGroup A] {b : ℕ} [NeZero b] (L : Layers A ι b)

def slide : Equiv.Perm ((A × Fin b) × ι) where
  toFun p := (L.forward p.1 p.2,p.2)
  invFun p := (L.backward p.1 p.2,p.2)
  left_inv := by rintro ⟨x,i⟩; simp
  right_inv := by rintro ⟨x,i⟩; simp

def out (S : Set (A × Fin b)) : Set ((A × Fin b) × ι) :=
  {p | p.1 ∈ S ∧ L.forward p.1 p.2 ∉ S}

theorem out_finite [Finite ι] {S : Set (A × Fin b)} (hs : S.Finite) :
    (L.out S).Finite :=
  (hs.prod (finite_univ (α := ι))).subset fun _ hp => ⟨hp.1,mem_univ _⟩

theorem forward_injective (x : A × Fin b) : Function.Injective (L.forward x) := by
  intro i j h
  exact (L.moves _).injective (add_left_cancel (a := x.1) (congrArg Prod.fst h))

theorem forward_only (x y : A × Fin b) (i j : ι) (h : L.forward x i = y) :
    L.forward y j ≠ x := by
  subst y
  intro e
  have h₀ : (1 : Fin b)+1 = 0 := by
    apply add_left_cancel (a := x.2)
    rw [← add_assoc, add_zero]
    exact congrArg Prod.snd e
  have hv := congrArg Fin.val h₀
  have hb := L.large
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < b by omega),
    Nat.mod_eq_of_lt (show 1+1 < b by omega),Fin.val_zero] at hv
  omega

theorem boundary_count [Finite ι] {S : Set (A × Fin b)} (hs : S.Finite) :
    (exits L.graph S univ).Finite ∧ (exits L.graph S univ).ncard = 2*(L.out S).ncard := by
  let P := S ×ˢ (univ : Set ι)
  let Q := L.slide ⁻¹' P
  have hf : P.Finite := hs.prod finite_univ
  have hq : Q.Finite := hf.preimage L.slide.injective.injOn
  have eq : L.out S = P \ Q := by
    ext ⟨x,i⟩
    simp [P,Q,slide,out]
  have he : (P \ Q).ncard = (Q \ P).ncard := by
    apply (ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff hf hq).mp
    rw [show Q = L.slide.symm '' P from (L.slide.image_symm_eq_preimage _).symm,
      ncard_image_of_injective _ L.slide.symm.injective]
  let f := fun p : (A × Fin b) × ι => (p.1,L.forward p.1 p.2)
  let g := fun p : (A × Fin b) × ι => (L.forward p.1 p.2,p.1)
  have hfi : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    exact Prod.ext rfl (L.forward_injective _ h)
  have hgi : Function.Injective g := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    obtain ⟨h,rfl⟩ := Prod.mk.inj h
    exact Prod.ext rfl (L.forward_injective _ h)
  have hd : Disjoint (f '' (P \ Q)) (g '' (Q \ P)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨x,i⟩,_,rfl⟩ ⟨⟨y,j⟩,_,h⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact L.forward_only y x j i h₁ h₂.symm
  have hr : exits L.graph S univ = (f '' (P \ Q)) ∪ (g '' (Q \ P)) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨hx,⟨i,e⟩|⟨i,e⟩,hy,_⟩
      · exact Or.inl ⟨(x,i),by simp [P,Q,slide,hx,e,hy], Prod.ext rfl e⟩
      exact Or.inr ⟨(y,i),by simp [P,Q,slide,hx,e,hy], Prod.ext e rfl⟩
    rintro (⟨⟨z,i⟩,h,e⟩|⟨⟨z,i⟩,h,e⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simp [P,Q,slide] at h
      exact ⟨h.1,L.adjacent _ _,h.2,mem_univ _⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp [P,Q,slide] at h
    exact ⟨h.1,(L.adjacent _ _).symm,h.2,mem_univ _⟩
  rw [hr]
  have hu : (f '' (P \ Q)).Finite := hf.sdiff.image f
  have hv : (g '' (Q \ P)).Finite := hq.sdiff.image g
  refine ⟨hu.union hv,?_⟩
  rw [ncard_union_eq hd hu hv,ncard_image_of_injective _ hfi,ncard_image_of_injective _ hgi,
    eq,he,two_mul]

end RegularDissection.Matching.Layers
