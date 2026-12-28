import RegularDissection.GlideLayer
import RegularDissection.GlideCrossing

/-! Concentric layers without a distinguished initial segment of the path. -/
noncomputable section
open Function Finset
namespace RegularDissection.Glide
variable {r : ℂ} {D : Path ℂ} {E : ℂ → ℂ → ℤ}

def moved (D : Path ℂ) (j : ℕ) : Path ℂ := fun E => D (pull (addAt j) E)

def block (D : Path ℂ) (r : ℂ) (s j : ℕ) (E : ℂ → ℂ → ℤ) :=
  ∑ i ∈ range (length j s), (-1:ℤ)^i * border D (step r (amount s)) 1 0
    (pull ((step r (amount s))^[i]) (pull (addAt j) E))

theorem four_sides (hr : r * star r = 1) (hs : Reversed D) (j s : ℕ)
    (he : ∀ u v, E u v = -E v u) (hl : ∀ a w, Along E a w) :
    block D r s j E = moved D j E - moved D j (pull (turn r) E) +
     E (turn r (j+1)) (j+1) - E (turn r j) j := by
  let G := step r (amount s)
  have h := odd_chain hr (amount s) (length_odd j s) D
    (E := pull (addAt j) E) (fun u v => he _ _) (fun a w => along_add hl a w j)
  have e : pull (G^[length j s]) (pull (addAt j) E) =
      pull mirror (pull (addAt j) (pull (turn r) E)) := by
    funext p q
    simp only [pull,G,layer_end hr]
  have b : D (pull (G^[length j s]) (pull (addAt j) E)) = -moved D j (pull (turn r) E) := by
    rw [e]
    exact hs _ (fun u v => he _ _)
  dsimp only at h
  rw [b] at h
  refine h.trans ?_
  have h₀ : addAt j (mirror 0) = (j:ℂ)+1 := by simp [addAt,mirror]
  have h₁ : addAt j (mirror 1) = (j:ℂ) := by simp [addAt,mirror]
  change moved D j E + -moved D j _ +
    E (addAt j (G^[length j s] 0)) (addAt j 1) +
      E (addAt j 0) (addAt j (G^[length j s] 1)) = _
  rw [layer_end hr,layer_end hr,h₀,h₁,show addAt j 0 = (j:ℂ) by simp [addAt],
    he j (turn r j)]
  rfl

def outline (r : ℂ) (n j : ℕ) (E : ℂ → ℂ → ℤ) :=
  ∑ k ∈ range n, E ((turn r)^[k+1] j) ((turn r)^[k] j)

theorem annulus {n : ℕ} (hn : r^n = 1) (hr : r * star r = 1) (hs : Reversed D)
    (j s : ℕ) (he : ∀ u v, E u v = -E v u) (hl : ∀ a w, Along E a w) :
    ∑ k ∈ range n, block D r s j (pull ((turn r)^[k]) E) =
      outline r n (j+1) E - outline r n j E := by
  have ht : (turn r)^[n] = id := by
    funext z
    rw [power_turn,hn,one_mul,id_eq]
  have h (k : ℕ) := four_sides hr hs j s (E := pull ((turn r)^[k]) E)
    (fun u v => he _ _) (fun a w => along_turn hl r a w k)
  simp_rw [h]
  rw [sum_sub_distrib,rotate_sum _ _ _ ht]
  simp only [outline,Nat.cast_succ]
  rfl

theorem rings {n : ℕ} (hn : r^n = 1) (hr : r * star r = 1)
    (hs : Reversed D) (s t : ℕ) (z : ℂ) :
    ∑ j ∈ range t, ∑ k ∈ range n, block D r s j (pull ((turn r)^[k]) (crossing z)) =
      outline r n t (crossing z) := by
  simp_rw [annulus hn hr hs _ s (crossing_reverse z) (crossing_along z)]
  rw [sum_range_sub (fun j => outline r n j (crossing z))]
  simp [outline,power_turn,crossing,edge]

end RegularDissection.Glide
