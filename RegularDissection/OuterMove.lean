import RegularDissection.OuterCells

/-! The inner region needs no further move. -/
noncomputable section
open Pentagon Set Filter
open OddFour (vertex)
namespace RegularDissection.Blocks.Wedge
open Steps
variable {n N L : ℕ} [NeZero n] {s l d : ℝ}

theorem inward_spin (i : Fin n) (j : Option (Fin n)) (x : Plane) :
    spin i (inward N L j x) = inward N L (j.map (i+·)) (spin i x) := by
  simp only [inward,move_apply,map_add,map_nsmul,offset_spin]

theorem inward_reflect (j : Option (Fin n)) (x : Plane) :
    reflectLinear (inward N L j x) = inward N L (j.map Neg.neg) (reflectLinear x) := by
  simp only [inward,move_apply,map_add,map_nsmul,reflected_offset]

theorem sector_move (hn : 3 ≤ n) (hl : 0 < l) (hs : 3*l ≤ s) (he : l = (L:ℝ)*N) :
    ∀ i, ∀ x ∈ sector n s l i, inward N L i x ∈ enlarged n (s-l) := by
  have h₀ (y : Plane) (hy : y ∈ K n s) (hu : y ∉ enlarged n (s-l)) :
      inward N L (some (0 : Fin n)) y ∈ enlarged n (s-l) := by
    have hm : inward N L (some (0 : Fin n)) y = y + (-l) • vertex n 0 := by
      simp only [inward,move_apply,offset,← Nat.cast_smul_eq_nsmul ℝ,he]
      module
    rw [hm]; exact move_in hn hl hs hy hu
  rintro (_|i) x hx
  · simpa only [inward,move_apply,offset,smul_zero,add_zero,sector] using hx
  rw [← spin_region (-i),inward_spin,Option.map_some,neg_add_cancel]
  have hy : spin (-i) x ∉ enlarged n (s-l) := fun h => hx.1 ((spin_region _).mp h)
  by_cases h : spin (-i) x ∈ K n s
  · exact h₀ _ h hy
  have hf : reflectLinear (spin (-i) x) ∈ K n s :=
    Classical.byContradiction fun e => hx.2 (iff_of_false h e)
  rw [← reflect_region,inward_reflect,Option.map_some,neg_zero]
  exact h₀ _ hf (fun he => hy (reflect_region.mp he))

def cut (hn : 3 ≤ n) (hl : 0 < l) (hs : 3*l ≤ s) (he : l = (L:ℝ)*N)
    (hd : 0 ≤ d) (hi : ∀ x ∈ enlarged n (s-l), deep n s d x) :
    Cut n N L (enlarged n s) s d (Option (Fin n)) where
  cell := sector n s l
  index := id
  rule := sector_rule hn s l
  cover := sector_cover hn (by linarith) fun x hx => (hi x hx).mem hd
  inside := fun i x hx => hi _ (sector_move hn hl hs he i x hx)

end RegularDissection.Blocks.Wedge
