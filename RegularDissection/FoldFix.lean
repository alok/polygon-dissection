import RegularDissection.Equivariant
import RegularDissection.FoldCover

/-! A defect supported in the smaller polygon is fixed after summing copies. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Blocks.Wedge
open Steps
variable {n a b N L k : ℕ} [NeZero n] [NeZero a] [NeZero b] {s l c d : ℝ}

theorem fixed (N L : ℕ) {w : Signal}
    (h : ∀ᶠ x in residual Plane, x ∉ enlarged n (s-l) → w x = 0) :
    fold n N L s l w =ᶠ[residual Plane] w := by
  let u (i : Option (Fin n)) := push (inward N L i) (ink (sector n s l i) * w)
  change (∑ i, u i) =ᶠ[residual Plane] w
  rw [Fintype.sum_option]
  have h₀ : u none =ᶠ[residual Plane] w := by
    have hI (x : Plane) : (inward N L (none : Option (Fin n))).symm x = x := by
      apply (inward N L (none : Option (Fin n))).symm_apply_eq.mpr
      simp [inward,offset]
    filter_upwards [h] with x hx
    by_cases he : x ∈ enlarged n (s-l)
    · simp [u,push,hI,ink,sector,he]
    simp [u,push,hI,hx he]
  have hi (i : Fin n) : u (some i) =ᶠ[residual Plane] (0 : Signal) := by
    apply push_congr (inward N L (some i)) (v := 0)
    filter_upwards [h] with x hx
    by_cases he : x ∈ enlarged n (s-l)
    · simp [sector,ink,he]
    simp [hx he]
  simpa only [Finset.sum_const_zero,add_zero] using h₀.add (sum_eventually hi)

theorem initial {D : Steps a b} {E : Set Plane} (hn : 3 ≤ a*b)
    (hm : D.Margins N c) (hd : 0 ≤ d) (hl : 0 < l) (hs : 3*l ≤ s)
    (he : l = (L:ℝ)*N) (hk : s = 4*l*k)
    (hi : ∀ x ∈ enlarged (a*b) (s-l), deep (a*b) s (d+3*c+‖D.v‖) x)
    (h : D.Collar s (enlarged (a*b) (s-l)) E) :
    ∃ P, D.Initial s d P := by
  have hs' : 0 < s := by linarith
  have hc := hm.nonneg
  have hz : d ≤ d+3*c+‖D.v‖ := by linarith [norm_nonneg D.v]
  obtain ⟨w,hw,hc'⟩ := paired_cover hn hs' (show s = 4*(L:ℝ)*N*k by rw [hk,he]; ring)
  apply h.initial hd hm (fun x hx => (hi x hx).mono hz)
    (cut hn hl hs he (hd.trans hz) hi) _ hw hc'
  intro w he'
  change copies a b (fold (a*b) N L s l w) =ᶠ[residual Plane] copies a b w
  rw [fold_copies]
  exact fixed N L he'

end RegularDissection.Blocks.Wedge
