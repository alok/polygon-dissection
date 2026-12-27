import RegularDissection.Scale

/-! The geometric input left by the local argument is only an odd cover,
exact in a collar of fixed width. -/
noncomputable section
open Pentagon Filter Set SimpleGraph OddFour.Copies
open scoped Classical
open OddFour (polygon)
namespace RegularDissection
variable {n : ℕ} {s d : ℝ}

/-- Every displacement of length at most d stays inside the frame. -/
def deep (n : ℕ) (s d : ℝ) (x : Plane) :=
  ∀ u : Plane, ‖u‖ ≤ d → x + u ∈ enlarged n s

theorem deep.mem (hd : 0 ≤ d) {x : Plane} (h : deep n s d x) : x ∈ enlarged n s := by
  simpa using h 0 (by simpa using hd)

theorem deep.mono {e : ℝ} (hle : e ≤ d) {x : Plane} (h : deep n s d x) : deep n s e x :=
  fun u hu => h u (hu.trans hle)

theorem spin_enlarged (i : Fin n) {x : Plane} (h : x ∈ enlarged n s) :
    spin i x ∈ enlarged n s := by
  change s⁻¹ • spin i x ∈ polygon n
  rw [← map_smul]
  exact spin_mem i h

namespace Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b)

theorem edge_size {x y : Node b} (h : D.model.graph.Adj x y) : ‖y.1 - x.1‖ = ‖D.v‖ := by
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩
  · change ‖x.1 + D.model.moves x.2 i - x.1‖ = _
    rw [add_sub_cancel_left,D.length]
  change ‖y.1 - (y.1 + D.model.moves y.2 i)‖ = _
  rw [norm_sub_rev,add_sub_cancel_left,D.length]

theorem disk_size {R : ℕ} {x : Node b} (h : x ∈ disk D.model.graph 0 R) :
    ‖x.1‖ ≤ R * ‖D.v‖ := by
  induction R generalizing x with
  | zero =>
    simp only [disk_zero,mem_singleton_iff] at h
    simp [h]
  | succ r ih =>
    rcases back h with rfl|⟨z,hz,he⟩
    · simp; positivity
    have h₁ := norm_add_le (x.1-z.1) z.1
    rw [sub_add_cancel,D.edge_size he] at h₁
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact h₁.trans (add_le_add_right (ih hz) _)

def Initial (s d : ℝ) (E : Set Plane) :=
  PlaneRule (· ∈ E) ∧ ∀ᶠ x in residual Plane,
    D.count E x = mark (enlarged (a*b) s) x ∨
    Odd (D.count E x) ∧ deep (a*b) s d x

theorem from_initial {R : ℕ} {E : Set Plane} (hs : 0 < s) (hR : D.Radius R)
    (h : D.Initial s (R * ‖D.v‖) E) : CanDissect (a*b) (4*a) := by
  apply D.on_polygon hs hR h.1
  filter_upwards [h.2] with p hp
  rcases hp with he|⟨ho,hd⟩
  · exact Or.inl he
  by_cases h₁ : D.count E p = 1
  · exact .inl (by rw [h₁,mark_apply,ite_eq_left (hd.mem (by positivity))])
  refine .inr ⟨by obtain ⟨k,hk⟩ := ho; omega,ho,fun x => ?_⟩
  rw [base_apply]
  exact spin_enlarged _ (hd _ (D.disk_size x.property))

/-- The displacement vector is fixed before the collar width is chosen. -/
theorem sufficient (h : ∀ d : ℝ, 0 ≤ d → ∃ s : ℝ, 0 < s ∧ ∃ E, D.Initial s d E) :
    CanDissect (a*b) (4*a) := by
  obtain ⟨R,hr⟩ := D.local_matching
  obtain ⟨s,hs,E,he⟩ := h (R * ‖D.v‖) (by positivity)
  exact D.from_initial hs (R := R) hr he

end Blocks.Steps
end RegularDissection
