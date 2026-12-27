import RegularDissection.OrbitCount

/-! Different regions can contribute to the same prototype. The motions
are fixed throughout, while the choice of orbit representatives can vary. -/

noncomputable section
open Set Pentagon Filter

namespace RegularDissection
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n k : ℕ}
  {g : ι → (Plane ≃ᵢ Plane)} {p q : Weight}

/-- The prescribed motions generate precisely the dihedral copies of
the given weighted region, with multiplicity. -/
def OrbitTiling (n : ℕ) (g : ι → (Plane ≃ᵢ Plane)) (p : Weight) :=
  ∃ w : Weight, HasRule w ∧ total g w =ᶠ[residual Plane] dihedralSum n p

theorem total_sum (g : ι → (Plane ≃ᵢ Plane)) (p : κ → Weight) :
    total g (∑ i, p i) = ∑ i, total g (p i) := by
  funext x
  simp only [total, Finset.sum_apply]
  exact Finset.sum_comm

theorem dihedralSum_sum (n : ℕ) (p : κ → Weight) :
    dihedralSum n (∑ i, p i) = ∑ i, dihedralSum n (p i) := by
  simp_rw [← around_sum, total_sum]

namespace OrbitTiling

theorem add (h : OrbitTiling n g p) (h' : OrbitTiling n g q) :
    OrbitTiling n g (p+q) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hf⟩ := h'
  refine ⟨u+v, hu.add hv, ?_⟩
  have ha : total g (u+v) = total g u + total g v := by
    funext x
    simp [total, Finset.sum_add_distrib]
  rw [ha, dihedralSum_add]
  exact he.add hf

theorem sum {r : κ → Weight} (h : ∀ i, OrbitTiling n g (r i)) :
    OrbitTiling n g (∑ i, r i) := by
  unfold OrbitTiling at h
  choose w hw he using h
  refine ⟨∑ i, w i, HasRule.sum hw, ?_⟩
  rw [total_sum, dihedralSum_sum]
  have ha : ∀ᶠ x in residual Plane, ∀ i, total g (w i) x = dihedralSum n (r i) x :=
    eventually_all.mpr he
  filter_upwards [ha] with x hx
  simp only [Finset.sum_apply, hx]

theorem transfer (h : OrbitTiling n g p)
    (he : dihedralSum n p =ᶠ[residual Plane] dihedralSum n q) : OrbitTiling n g q := by
  obtain ⟨w,hw,hg⟩ := h
  exact ⟨w,hw,hg.trans he⟩

theorem congr (h : OrbitTiling n g p) (he : p =ᶠ[residual Plane] q) :
    OrbitTiling n g q := h.transfer (dihedralSum_congr n he)

/-- On a region reflected across a symmetry axis, either half gives one
copy of the same collection of orbits. -/
theorem fold [NeZero n] (h : OrbitTiling n g p) (i j : Fin n)
    (he : (p + reflect (turn i p)) =ᶠ[residual Plane] (q + reflect (turn j q))) :
    OrbitTiling n g q := by
  apply h.transfer
  have hd := dihedralSum_congr n he
  rw [dihedralSum_add, dihedralSum_add, dihedralSum_reflect, dihedralSum_reflect,
      dihedralSum_turn, dihedralSum_turn] at hd
  filter_upwards [hd] with x hx
  simp only [Pi.add_apply] at hx
  omega

theorem complete (h : OrbitTiling n g (mark (Fan.half n))) (hn : 3 ≤ n)
    (hk : Fintype.card ι = k) : CanDissect n k := by
  obtain ⟨w,hw,he⟩ := h
  exact weighted_frame hn hw (he.trans (fundamental_count hn)) hk

end OrbitTiling
end RegularDissection
