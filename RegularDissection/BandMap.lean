import RegularDissection.BandGround

/-! Transport through a change of axes; cut a vertical-only paving
at any real horizontal coordinate. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} {D E S : Set XY}

theorem Paved.map (h : Paved m D S) (F : XY → XY) (hF : Function.Injective F)
    (ht : ∀ U, Shape U → Shape (F '' U))
    (hs : ∀ d ∈ D, ∃ e ∈ E, ∀ p : XY, ∀ k : ℕ, F (p + k • d) = F p + k • e) :
    Paved m E (F '' S) := by
  induction h with
  | empty => rw [image_empty]; exact .empty
  | union _ _ hd ha hb =>
    rw [image_union]
    refine .union ha hb (disjoint_left.mpr ?_)
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
    exact disjoint_left.mp hd hp (hF he ▸ hq)
  | @bar S T d hd hS ins cov uniq =>
    obtain ⟨e,he,hw⟩ := hs d hd
    refine .bar he (ht S hS) ?_ ?_ ?_
    · rintro _ ⟨p,hp,rfl⟩ i
      exact ⟨_,ins p hp i,hw p i.val⟩
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨x,hx,i,rfl⟩ := cov z hz
      exact ⟨_,⟨x,hx,rfl⟩,i,(hw x _).symm⟩
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ i j hh
    rw [← hw,← hw] at hh
    exact uniq p hp q hq i j (hF hh)

theorem Paved.crop (h : Paved m {north} S) (hd : north ∈ D) (l r : ℝ) :
    Paved m D (S ∩ zone l r) := by
  induction h with
  | empty => rw [empty_inter]; exact .empty
  | union _ _ hd ha hb =>
    rw [union_inter_distrib_right]
    exact .union ha hb (hd.mono inter_subset_left inter_subset_left)
  | @bar S T d he hs ins cov uniq =>
    have ee : d = north := he
    subst d
    have hu (p : XY) (k : ℕ) : p + k • north ∈ zone l r ↔ p ∈ zone l r := by
      simp [zone,north]
    refine .bar hd (hs.inter (zone_shape l r)) ?_ ?_ ?_
    · rintro p ⟨hp,hz⟩ i
      exact ⟨ins p hp i,(hu p i.val).mpr hz⟩
    · rintro p ⟨hp,hz⟩
      obtain ⟨x,hx,i,rfl⟩ := cov p hp
      exact ⟨x,⟨hx,(hu _ _).mp hz⟩,i,rfl⟩
    exact fun p hp q hq => uniq p hp.1 q hq.1

theorem Reach.restrict {l r s t : ℝ} {A B : Set XY}
    (h : Reach m {north} l r A B) (hd : north ∈ D) (hl : l ≤ s) (hr : t ≤ r) :
    Reach m D s t A B := by
  obtain ⟨N,hN⟩ := h
  have hs : zone s t ⊆ zone l r := fun _ hx => ⟨hl.trans hx.1,hx.2.trans_le hr⟩
  refine ⟨N,fun n hn => ⟨fun p hp => (hN n hn).inside p (hs hp),?_⟩⟩
  have he (k : ℝ) : band s t A B k = band l r A B k ∩ zone s t := by
    ext p
    exact ⟨fun hx => ⟨⟨hs hx.1,hx.2⟩,hx.1⟩, fun hx => ⟨hx.2,hx.1.2⟩⟩
  rw [he]
  exact (hN n hn).paved.crop hd s t

end RegularDissection.Bands
