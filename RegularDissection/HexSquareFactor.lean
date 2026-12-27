import RegularDissection.HookRing
import RegularDissection.HookShape

/-! Every positive multiple of a nontrivial square is a number of
congruent pieces of the regular hexagon, in the original sense. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection
open OddFour (polygon vertex polygon_closure_interior polygon_interior_nonempty)

theorem hex_square_multiple {p t : ℕ} (hp : 2 ≤ p) (ht : 0 < t) :
    CanDissect 6 (p^2*t) := by
  by_cases h4 : p = 4
  · subst p
    rw [show 4^2*t = 2*(8*t) by ring]
    exact hex_even _ (by omega)
  obtain ⟨G,f,L,hf,he⟩ := (Hex.packed p hp h4).lifts (by omega)
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hc : total (@translate t (Hex.stepWidth G ht')) (Hex.slice G t) =ᶠ[residual Plane]
      Hex.tiles G Hex.hook := by
    rw [Hex.cut_eq]
    exact Hex.hook_shape G
  have hu : IsCompact (polygon 6) := (finite_range (vertex 6)).isCompact_convexHull ℝ
  obtain ⟨_,h⟩ := weighted_refine hu (polygon_closure_interior (by decide))
    (polygon_interior_nonempty (by decide)) (Hex.slice_rule G t) hc he
  exact h.canDissect (by simp [hf])

theorem hex_square_factor {p k : ℕ} (hk : 0 < k) (hp : 2 ≤ p) (hd : p^2 ∣ k) :
    CanDissect 6 k := by
  obtain ⟨t,rfl⟩ := hd
  exact hex_square_multiple hp (Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk; omega))

theorem hex_known {k : ℕ} (hk : 2 ≤ k)
    (h : 2 ∣ k ∨ 3 ∣ k ∨ k = 5 ∨ k = 7 ∨ ∃ p, 2 ≤ p ∧ p^2 ∣ k) : CanDissect 6 k := by
  rcases h with h|h|rfl|rfl|⟨p,hp,h⟩
  · exact hexagon hk (Or.inl h)
  · exact hexagon hk (Or.inr h)
  · exact hex_five
  · exact hex_seven
  exact hex_square_factor (by omega) hp h

end RegularDissection
