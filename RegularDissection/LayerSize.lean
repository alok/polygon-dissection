import RegularDissection.Layers

/-! Uniform polynomial ball growth, in the coefficient box of the finite
list of allowed displacements. No lattice basis or discreteness is required. -/

open SimpleGraph Set OddFour.Copies
open scoped Classical

namespace RegularDissection.Matching.Layers
variable {A ι : Type*} [AddCommGroup A] {b : ℕ} [NeZero b] [Fintype ι]
  (L : Layers A ι b)

def weight (v : Fin b × ι → ℤ) := ∑ i, v i • L.moves i.1 i.2

omit [NeZero b] in
private theorem add_weight (v : Fin b × ι → ℤ) (i : Fin b × ι) (k : ℤ) :
    L.weight (fun j => v j + if i = j then k else 0) =
      L.weight v + k • L.moves i.1 i.2 := by
  simp [weight,add_smul,Finset.sum_add_distrib,ite_smul]

theorem coordinates {x y : A × Fin b} {t : ℕ} (h : y ∈ disk L.graph x t) :
    ∃ v : Fin b × ι → ℤ, (∀ i, -(t : ℤ) ≤ v i ∧ v i ≤ (t : ℤ)) ∧
      y.1 = x.1 + L.weight v := by
  induction t generalizing y with
  | zero =>
    simp only [disk_zero,mem_singleton_iff] at h
    exact ⟨fun _ => 0,by intro i; simp,by simp [weight,h]⟩
  | succ t ih =>
    rcases back h with h | ⟨z,hz,hzy⟩
    · exact ⟨fun _ => 0,by intro i; dsimp; omega,by simp [weight,h]⟩
    obtain ⟨v,hv,he⟩ := ih hz
    obtain ⟨j,k,hk,hs⟩ : ∃ j : Fin b × ι, ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
        y.1 = z.1 + k • L.moves j.1 j.2 := by
      rcases hzy with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact ⟨(z.2,i),1,Or.inl rfl,by simp [forward]⟩
      exact ⟨(y.2,i),-1,Or.inr rfl,by simp [forward]⟩
    refine ⟨fun i => v i + if j = i then k else 0,?_,?_⟩
    · intro i
      have := hv i
      dsimp
      split <;> omega
    rw [add_weight,← add_assoc,← he,hs]

theorem size (x : A × Fin b) (t : ℕ) :
    (disk L.graph x t).Finite ∧
      (disk L.graph x t).ncard ≤ b*(2*t+1)^(b * Fintype.card ι) := by
  let f (p : Fin b × (Fin b × ι → Fin (2*t+1))) : A × Fin b :=
    (x.1 + L.weight (fun i => ((p.2 i).val : ℤ) - t),p.1)
  have sub : disk L.graph x t ⊆ range f := by
    intro y hy
    obtain ⟨v,hv,he⟩ := L.coordinates hy
    let g (i : Fin b × ι) : Fin (2*t+1) := ⟨(v i + t).toNat,by have := hv i; omega⟩
    have hg : (fun i => ((g i).val : ℤ) - t) = v := by
      funext i
      dsimp [g]
      have := hv i
      omega
    exact ⟨(y.2,g),Prod.ext (by change x.1 + L.weight _ = y.1; rw [hg,← he]) rfl⟩
  refine ⟨(Set.finite_range _).subset sub,(ncard_le_ncard sub).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  simp [Set.ncard_univ,Nat.card_eq_fintype_card]

end RegularDissection.Matching.Layers
