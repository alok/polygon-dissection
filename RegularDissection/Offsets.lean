import RegularDissection.Reach
import RegularDissection.Commutator

/-! One depth margin for all offsets, independent of both integer factors. -/
noncomputable section
open Set Pentagon
open OddFour (vertex vertex_root)
namespace RegularDissection.Blocks.Steps

def offset {n : ℕ} (N : ℕ) : Option (Fin n) → Plane
  | none => 0
  | some i => -(N • vertex n i)

theorem offset_spin {n : ℕ} [NeZero n] (N : ℕ) (i : Fin n) (j : Option (Fin n)) :
    spin i (offset N j) = offset N (j.map (i+·)) := by
  cases j with
  | none => exact map_zero _
  | some j =>
    have e (k : Fin n) : vertex n k = spin k (complexToPlane 1) := by
      rw [vertex_root,spin_complex,mul_one]
    simp only [offset,Option.map_some,map_neg,map_nsmul,e,spin_add]

variable {a b N : ℕ} [NeZero a] [NeZero b] {D : Steps a b} {c : ℝ}

structure Margins (D : Steps a b) (N : ℕ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  runs : ∀ i j : Option (Fin (a*b)), D.Runs c (move (offset N i - offset N j))
  size : ∀ i j : Option (Fin (a*b)), ‖offset N i - offset N j‖ ≤ c

theorem VertexPeriod.margins (h : D.VertexPeriod N) : ∃ c : ℝ, D.Margins N c := by
  let I := Option (Fin (a*b))
  have hm : ∀ i : I, D.Movable (offset N i) := by
    rintro (_|i)
    · exact Movable.zero
    exact (h.all i).neg
  choose k hk using fun p : I × I => (hm p.1).sub (hm p.2)
  let f (p : I × I) := max (k p) ‖offset N p.1 - offset N p.2‖
  obtain ⟨c,hc⟩ := (finite_range f).bddAbove
  have he (i j : I) := le_trans (le_max_left _ _) (hc (mem_range_self (f := f) (i,j)))
  exact ⟨c,(hk (none,none)).nonneg.trans (he _ _),fun i j => (hk (i,j)).wider (he i j),
    fun i j => (le_max_right _ _).trans (hc (mem_range_self (f := f) (i,j)))⟩

theorem Margins.between (h : D.Margins N c) (i j l m : Option (Fin (a*b))) (k L : ℕ) :
    D.Reach (3*c) (L • (k • (offset N i - offset N j) + (offset N l - offset N m))) := by
  exact Reach.smul (Reach.wider
    (Reach.append (Reach.smul (Runs.reach (h.runs i j)) k) (h.runs l m) h.nonneg)
    (by linarith [h.size l m])) L

end RegularDissection.Blocks.Steps
