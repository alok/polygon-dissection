import RegularDissection.LayerLoss

/-! A small forward cut would force a unique nonempty layer containing
only one point. There is no need to sum variations around the cycle. -/
open Set SimpleGraph OddFour.Copies
namespace RegularDissection.Matching

variable {b : ℕ} [NeZero b]

private theorem peak {q : ℕ} (hq : 3 ≤ q) (hb : 3 ≤ b) (s e : Fin b → ℕ)
    (hd : ∀ j, s j ≤ s (j+1)+1)
    (he : ∀ j, 0 < s j → s (j+1) ≤ s j → q ≤ e j + 1)
    (hp : ∀ j k, j ≠ k → e j + e k ≤ q) :
    ∃ j, s j ≤ 1 ∧ ∀ k, k ≠ j → s k = 0 := by
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  have hm (k : Fin b) := hmax k (Finset.mem_univ k)
  refine ⟨j,?_⟩
  by_cases hj : s j = 0
  · exact ⟨by omega, fun k _ => Nat.eq_zero_of_le_zero ((hm k).trans_eq hj)⟩
  have hhigh := he j (by omega) (hm _)
  have grow (k : Fin b) (hk : k ≠ j) (hs : 0 < s k) : s k < s (k+1) := by
    by_contra! h
    have := he k hs h
    have := hp k j hk
    omega
  have h₁ : j+1 ≠ j := by
    intro h
    have hv := congrArg Fin.val (show (1 : Fin b) = 0 by
      exact add_left_cancel (a := j) (h.trans (add_zero _).symm))
    rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < b by omega), Fin.val_zero] at hv
    omega
  have h₂ : j+1+1 ≠ j := by
    intro h
    have hv := congrArg Fin.val (show (1 : Fin b)+1 = 0 by
      apply add_left_cancel (a := j); rw [← add_assoc,h,add_zero])
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < b by omega),
      Nat.mod_eq_of_lt (show 1+1 < b by omega),Fin.val_zero] at hv
    omega
  have hs : s j ≤ 1 := by
    by_contra! h
    have hl := hd j
    have ha := grow _ h₁ (by omega)
    have hc := grow _ h₂ (by omega)
    have hm' := hm (j+1+1+1)
    omega
  refine ⟨hs,?_⟩
  intro k hk
  by_contra h
  have := grow k hk (by omega)
  have := hm (k+1)
  omega

namespace Layers
variable {A ι : Type*} [AddCommGroup A] [IsAddTorsionFree A] [Fintype ι]
  (L : Layers A ι b) {S : Set (A × Fin b)}

theorem small_cut (hq : 3 ≤ Fintype.card ι) (hs : S.Finite)
    (hcut : (L.out S).ncard ≤ Fintype.card ι) : S.Subsingleton := by
  let U (j : Fin b) := {x : A | (x,j) ∈ S}
  have hf (j : Fin b) : (U j).Finite :=
    hs.preimage (f := fun x => (x,j)) (fun _ _ _ _ h => (Prod.mk.inj h).1)
  let W (j : Fin b) := loss (U j) (U (j+1)) (L.moves j)
  let E (j : Fin b) := {p ∈ L.out S | p.1.2 = j}
  have hE (j : Fin b) : (E j).Finite := (L.out_finite hs).subset (sep_subset ..)
  have hcard (j : Fin b) : (E j).ncard = (W j).ncard := by
    let f (z : A × ι) := ((z.1,j),z.2)
    have h : E j = f '' W j := by
      ext ⟨⟨x,k⟩,i⟩
      constructor
      · rintro ⟨h,hk⟩
        change k = j at hk
        subst k
        exact ⟨(x,i),h,rfl⟩
      rintro ⟨⟨x',i'⟩,hm,he⟩
      simp only [f,Prod.mk.injEq] at he
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
      exact ⟨hm,rfl⟩
    have hi : Function.Injective f := by
      rintro ⟨x,i⟩ ⟨y,k⟩ he
      simpa [f] using he
    rw [h,ncard_image_of_injective _ hi]
  have hd (j : Fin b) : (U j).ncard ≤ (U (j+1)).ncard + 1 := by
    have ht := (ncard_le_ncard (show E j ⊆ L.out S from sep_subset ..)
      (L.out_finite hs)).trans hcut
    rw [hcard] at ht
    have he := loss.drop (L.moves j) (hf j) (hf (j+1))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card ι by omega)
    rw [Nat.succ_mul]
    unfold W at ht
    omega
  have he (j : Fin b) (hp : 0 < (U j).ncard) (hc : (U (j+1)).ncard ≤ (U j).ncard) :
      Fintype.card ι ≤ (E j).ncard + 1 := by
    rw [hcard]
    exact loss.many _ (hf _) (hf _) (nonempty_of_ncard_ne_zero hp.ne') hc
  have hp (j k : Fin b) (hne : j ≠ k) :
      (E j).ncard + (E k).ncard ≤ Fintype.card ι := by
    have dis : Disjoint (E j) (E k) := Set.disjoint_left.mpr fun _ h h' => hne (h.2.symm.trans h'.2)
    rw [← ncard_union_eq dis (hE j) (hE k)]
    exact (ncard_le_ncard (union_subset (sep_subset ..) (sep_subset ..)) (L.out_finite hs)).trans hcut
  obtain ⟨j,hj,hk⟩ := peak hq L.large (fun j => (U j).ncard) (fun j => (E j).ncard) hd he hp
  have hall (x : A) (k : Fin b) (hx : (x,k) ∈ S) : k = j := by
    by_contra hne
    have h := ncard_pos (s := U k) (hf k) |>.mpr ⟨x,hx⟩
    exact h.ne' (hk k hne)
  rintro ⟨x,k⟩ hx ⟨y,l⟩ hy
  obtain rfl := hall x k hx
  obtain rfl := hall y l hy
  exact Prod.ext ((ncard_le_one_iff (hf _)).mp hj hx hy) rfl

end Layers
end RegularDissection.Matching
