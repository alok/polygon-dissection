import RegularDissection.Reduce

/-! Neighbour growth from an odd closed walk of permutations. The orbit
of a point need not be simple. The permutations need not be automorphisms. -/

open Set SimpleGraph OddFour.Copies
namespace RegularDissection.Matching
variable {V : Type*} {X : SimpleGraph V} {m : ℕ}

/-- Preimages at distance two nearly agree when an independent set has
few neighbours. The two end preimages are disjoint, which forces growth. -/
theorem odd_walk_gain (g : ℕ → Equiv.Perm V)
    (hadj : ∀ i < 2*m, ∀ x, X.Adj (g i x) (g (i+1) x))
    (hclose : ∀ x, X.Adj (g 0 x) (g (2*m) x)) : Gain X m := by
  intro S T hs ht hi hn
  let U (i : ℕ) := g i ⁻¹' S
  let W (i : ℕ) := g i ⁻¹' T
  have hU (i : ℕ) : (U i).Finite := hs.preimage (g i).injective.injOn
  have hW (i : ℕ) : (W i).Finite := ht.preimage (g i).injective.injOn
  have huc (i : ℕ) : (U i).ncard = S.ncard := by
    rw [show U i = (g i).symm '' S by exact (Equiv.image_symm_eq_preimage _ _).symm,
      ncard_image_of_injective _ (g i).symm.injective]
  have hwc (i : ℕ) : (W i).ncard = T.ncard := by
    rw [show W i = (g i).symm '' T by exact (Equiv.image_symm_eq_preimage _ _).symm,
      ncard_image_of_injective _ (g i).symm.injective]
  have step (i : ℕ) (hi : i+2 ≤ 2*m) :
      (U i \ U (i+2)).ncard + S.ncard ≤ T.ncard := by
    have hl : U i ⊆ W (i+1) := fun x hx => hn _ hx (hadj i (by omega) x)
    have hr : U (i+2) ⊆ W (i+1) := fun x hx => hn _ hx (hadj (i+1) (by omega) x).symm
    have h := ncard_le_ncard (s := (U i \ U (i+2)) ∪ U (i+2)) (union_subset (sdiff_subset.trans hl) hr) (hW (i+1))
    rwa [ncard_union_eq disjoint_sdiff_left ((hU _).sdiff) (hU _), huc, hwc] at h
  have bound (k : ℕ) (hk : k ≤ m) :
      (U 0 \ U (2*k)).ncard + k*S.ncard ≤ k*T.ncard := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub : U 0 \ U (2*(k+1)) ⊆ (U 0 \ U (2*k)) ∪ (U (2*k) \ U (2*k+2)) := by
        rw [Nat.mul_succ]
        exact fun x hx => by
          by_cases h : x ∈ U (2*k)
          · exact Or.inr ⟨h,hx.2⟩
          exact Or.inl ⟨hx.1,h⟩
      have h := (ncard_le_ncard hsub (((hU 0).sdiff).union ((hU _).sdiff))).trans
        (ncard_union_le _ _)
      have hr := step (2*k) (by omega)
      have hl := ih (by omega)
      rw [Nat.succ_mul k S.ncard, Nat.succ_mul k T.ncard]
      omega
  have he : Disjoint (U 0) (U (2*m)) :=
    Set.disjoint_left.mpr fun x hx hy => hi _ hx _ hy (hclose x)
  have h := bound m le_rfl
  have hdiff : U 0 \ U (2*m) = U 0 :=
    Subset.antisymm sdiff_subset fun _ hx => ⟨hx,Set.disjoint_left.mp he hx⟩
  rw [hdiff,huc] at h
  rwa [Nat.succ_mul,add_comm]

end RegularDissection.Matching
