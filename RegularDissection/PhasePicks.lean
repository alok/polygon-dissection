import RegularDissection.PhaseSteps

/-! The adjacent signed angles satisfy the finite directional criterion. -/
noncomputable section
open Pentagon
namespace RegularDissection.Blocks.Phase
open Wedge
variable {a b : ℕ} [NeZero a] [NeZero b] {p : Phase a b} {j : Fin b} {d e : ℤ}

theorem Allowed.next (h : p.Allowed j d) :
    p.system.Link j (j+1) (Steps.move (normal (a*b) d)) := by
  obtain ⟨i,hi⟩ := h.move
  rw [← hi]
  exact p.system.link_forward j i

theorem Allowed.previous (h : p.Allowed j d) :
    p.system.Link (j+1) j (Steps.move (normal (a*b) d)) := by
  have hc := h.opposite.next.symm
  have he : normal (a*b) (d+(a:ℤ)*b) = -normal (a*b) d := by
    rw [normal,normal,← ray.minus]
    congr 1; push_cast; ring
  have hi (x : Plane) : (Steps.move (-x)).symm = Steps.move x := by
    ext y : 1
    apply (Steps.move (-x)).symm_apply_eq.mpr
    simp
  rw [he,hi] at hc
  exact hc

omit [NeZero a] [NeZero b] in
theorem Pair.limit (h : p.Pair j d e) :
    -(↑(a*b):ℤ) ≤ 2*d ∧ 2*e ≤ ↑(a*b) := by
  have he : 2*b ≤ a*b := Nat.mul_le_mul_right b p.rows
  have h₁ := h.left
  have h₂ := h.right
  omega

theorem Pair.reverse (h : p.Pair j d e) (hn : 3 ≤ a*b) :
    ∃ w, p.system.Link (j+1) j (Steps.move w) ∧ radial (a*b) w < 0 := by
  have he : 2*b ≤ a*b := Nat.mul_le_mul_right b p.rows
  have h₁ := h.left
  have h₂ := h.right
  have h₃ := h.length
  by_cases hd : -(↑(a*b):ℤ) < 2*d
  · exact ⟨_,h.both.1.previous,Wedge.inward hn hd (by omega)⟩
  exact ⟨_,h.both.2.previous,Wedge.inward hn (by omega) (by omega)⟩

variable (p)

theorem directions : Nonempty p.system.Picks := by
  have hn : 3 ≤ a*b := p.layers.trans (Nat.le_mul_of_pos_left _ (by have := p.rows; omega))
  choose d e hp hq using p.chosen
  have h₁ (i : Fin b) := (hp i).left.2
  have h₂ (i : Fin b) := (hp i).right.1
  refine ⟨fun i => normal (a*b) (d i),fun i => normal (a*b) (e i),
    fun i => (hp i).both.1.next,fun i => (hp i).both.2.next,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => on_left hn (hp i).limit.1 (h₁ i)
  · exact fun i => on_right hn (h₂ i) (hp i).limit.2
  · exact fun i => nonincreasing hn (hp i).limit.1 (by have := h₁ i; omega)
  · exact fun i => nonincreasing hn (by have := h₂ i; omega) (hp i).limit.2
  · obtain ⟨h₃,h₄⟩ := hq p.l rfl
    rw [neg_mul,← Nat.cast_mul] at h₃
    rw [← Nat.cast_mul] at h₄
    exact ⟨p.l,Wedge.inward hn h₃ (by have := h₁ p.l; omega),
      Wedge.inward hn (by have := h₂ p.l; omega) h₄⟩
  · have hg (i) := equal_components hn (hp i).limit.1 (h₁ i) (h₂ i) (hp i).limit.2
    exact fun i j hi hj => (hp i).unique (hp j) (hg i hi) (hg j hj)
  intro i
  have hm := (hp (i-1)).reverse hn
  rw [sub_add_cancel] at hm
  exact hm

end RegularDissection.Blocks.Phase
