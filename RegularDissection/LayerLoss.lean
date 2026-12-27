import RegularDissection.LayerBoundary

/-! Two elementary estimates for the forward boundary at a single layer. -/

open Set SimpleGraph OddFour.Copies
open scoped Classical
namespace RegularDissection.Matching

variable {A ι : Type*} [AddCommGroup A] [Fintype ι]

/-- One copy of each lost point, marked by its step. -/
def loss (S T : Set A) (v : ι ↪ A) : Set (A × ι) :=
  {x | x.1 ∈ S ∧ x.1 + v x.2 ∉ T}

namespace loss
variable {S T : Set A} (v : ι ↪ A)

theorem finite (hs : S.Finite) (T : Set A) : (loss S T v).Finite :=
  (hs.prod (finite_univ (α := ι))).subset fun _ hx => ⟨hx.1,mem_univ _⟩

theorem drop (hs : S.Finite) (ht : T.Finite) :
    S.ncard * Fintype.card ι ≤ (loss S T v).ncard + T.ncard * Fintype.card ι := by
  let f : A × ι → A × ι := fun x => (x.1 - v x.2,x.2)
  have sub : (S ×ˢ (univ : Set ι)) ⊆ loss S T v ∪ f '' (T ×ˢ univ) := by
    rintro ⟨x,i⟩ ⟨hx,_⟩
    by_cases h : x + v i ∈ T
    · exact Or.inr ⟨(x + v i,i), ⟨h,mem_univ _⟩,by simp [f]⟩
    exact Or.inl ⟨hx,h⟩
  have hf := ht.prod (finite_univ (α := ι))
  have h := (ncard_le_ncard sub ((finite v hs T).union (hf.image f))).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_image_le hf) _))
  simpa only [ncard_prod,ncard_univ,Nat.card_eq_fintype_card] using h

variable [IsAddTorsionFree A]

private theorem translate_unique (hs : S.Finite) (hne : S.Nonempty) {a b : A}
    (he : (fun x => x+a) '' S = (fun x => x+b) '' S) : a = b := by
  by_contra hab
  have hstep (x : A) (hx : x ∈ S) : x+(a-b) ∈ S := by
    have hm : x+a ∈ (fun y => y+b) '' S := he ▸ mem_image_of_mem _ hx
    obtain ⟨y,hy,hy'⟩ := hm
    rw [← add_sub_assoc, ← hy', add_sub_cancel_right]
    exact hy
  obtain ⟨x,hx⟩ := hne
  let f : ℕ → A := fun n => x + n • (a-b)
  have hi : Function.Injective f := fun _ _ h =>
    IsAddTorsionFree.nsmul_left_injective (sub_ne_zero.mpr hab) (add_left_cancel h)
  apply infinite_range_of_injective hi
  apply hs.subset
  rintro _ ⟨n,rfl⟩
  unfold f
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc]
    exact hstep _ ih

theorem many (hs : S.Finite) (ht : T.Finite) (hne : S.Nonempty) (hc : T.ncard ≤ S.ncard) :
    Fintype.card ι ≤ (loss S T v).ncard + 1 := by
  let R := Prod.snd '' loss S T v
  have he (i : ι) (hi : i ∉ R) : (fun x => x + v i) '' S = T := by
    have hinj : Function.Injective (fun x => x+v i) := fun _ _ h => add_right_cancel h
    apply eq_of_subset_of_ncard_le _ (by rwa [ncard_image_of_injective _ hinj]) ht
    rintro _ ⟨x,hx,rfl⟩
    by_contra h
    exact hi ⟨(x,i),⟨hx,h⟩,rfl⟩
  have hsub : (univ \ R).Subsingleton := by
    intro i hi j hj
    exact v.injective (translate_unique hs hne ((he i hi.2).trans (he j hj.2).symm))
  have h := ncard_sdiff_add_ncard_of_subset (subset_univ R)
  rw [ncard_univ,Nat.card_eq_fintype_card] at h
  have h₀ := ncard_le_one_iff_subsingleton.mpr hsub
  have h₁ : R.ncard ≤ (loss S T v).ncard := ncard_image_le (finite v hs T)
  omega

end loss
end RegularDissection.Matching
