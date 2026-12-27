import RegularDissection.TriangleCells

/-! A sorted point has a unique integer address. The two layouts have
different total integer parts and therefore contribute disjointly. -/
noncomputable section
open Set Pentagon
open OddFour (polygon)
open scoped Classical
namespace RegularDissection.Tri
variable {N s : ℕ} {L : ℤ}

def regionAt (N : ℕ) (L : ℤ) := {x | x ∈ polygon 3 ∧ ordered N x ∧ height N x = L}

def selected (N : ℕ) := {x | x ∈ polygon 3 ∧ ordered N x}

theorem cell_sum (hN : 0 < N) {t : Finset Point} (ht : ↑t = triangle L) :
    (∑ q ∈ t, cells N (mark (seed N L)) q) = mark (regionAt N L) := by
  funext x
  rw [Finset.sum_apply]
  have he (q : Point) : cells N (mark (seed N L)) q x =
      if address N x = q ∧ height N x = L ∧ ordered N x then 1 else 0 := by
    simp only [cells,shift,mark_apply,seed_iff hN]
  simp_rw [he]
  by_cases h : x ∈ regionAt N L
  · obtain ⟨hp,ho,hh⟩ := h
    have ha : address N x ∈ t := by
      rw [← Finset.mem_coe,ht,← hh,address_mem hN]
      exact hp
    rw [Finset.sum_eq_single_of_mem _ ha]
    · simp [mark_apply,regionAt,hp,ho,hh]
    intro y _ hy
    simp [Ne.symm hy]
  rw [mark_apply,ite_eq_right h]
  apply Finset.sum_eq_zero
  intro y hy
  apply ite_eq_right
  rintro ⟨rfl,hh,ho⟩
  apply h
  exact ⟨(address_mem hN x).mp (by rw [hh,← ht]; exact hy),ho,hh⟩

theorem Layout.level (hN : 0 < N) (h : Layout (s+2) (triangle L)) :
    OrbitTiling 3 (rays 3 s (edge N)) (mark (regionAt N L)) := by
  have hg := grid N (seed_rule N L)
  have ht := h.finite (edge_flip N) hg
  have he := ht.coe_toFinset
  rw [← cell_sum hN he]
  exact h.tile (edge_flip N) hg he

theorem selected_tile (hN : 0 < N)
    (h₁ : Layout (s+2) (triangle (N-1))) (h₂ : Layout (s+2) (triangle (N-2))) :
    OrbitTiling 3 (rays 3 s (edge N)) (mark (selected N)) := by
  have he : mark (selected N) =
      mark (regionAt N (N-1)) + mark (regionAt N (N-2)) := by
    funext x
    by_cases hp : x ∈ polygon 3
    · by_cases h : ordered N x
      · have hh : height N x = N-1 ∨ height N x = N-2 := sum_levels _ h
        rcases hh with h₁|h₂
        · simp [mark_apply,regionAt,selected,hp,h,h₁]
        simp [mark_apply,regionAt,selected,hp,h,h₂]
      simp [mark_apply,regionAt,selected,hp,h]
    simp [mark_apply,regionAt,selected,hp]
  rw [he]
  exact (h₁.level hN).add (h₂.level hN)

end RegularDissection.Tri
