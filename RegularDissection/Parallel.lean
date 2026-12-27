import RegularDissection.Slots

/-! A finite list of linear parts is closed under composition and inversion. -/
noncomputable section
open Pentagon
namespace RegularDissection.Blocks
variable {a b n : ℕ} [NeZero a] [NeZero b] [NeZero n]

def orient (i : Fin n × Bool) (x : Plane) :=
  spin i.1 (if i.2 then reflectLinear x else x)

def Parallel (n : ℕ) (g : Motion) :=
  ∃ i : Fin n × Bool, ∀ x y, g x - g y = orient i (x-y)

namespace Parallel
variable {g h : Motion}

theorem one : Parallel n 1 := ⟨(0,false), fun x y => (spin_zero (x-y)).symm⟩

theorem slide (x : Plane) : Parallel n (IsometryEquiv.addRight x) :=
  ⟨(0,false), fun p q => by change p+x - (q+x) = spin (0 : Fin n) (p-q); simp⟩

omit [NeZero n] in
theorem rotate (i : Fin n) : Parallel n (spin i).toIsometryEquiv :=
  ⟨(i,false), fun _ _ => (map_sub (spin i) _ _).symm⟩

theorem reflection : Parallel n reflectIsometry :=
  ⟨(0,true), fun p q => by
    change reflectLinear p - reflectLinear q = spin (0 : Fin n) (reflectLinear (p-q))
    rw [map_sub,spin_zero]⟩

private theorem reflection_spin (i : Fin n) (p : Plane) :
    reflectLinear (spin i p) = spin (-i) (reflectLinear p) := reflect_spin _ _

theorem trans (hg : Parallel n g) (hh : Parallel n h) : Parallel n (g.trans h) := by
  obtain ⟨⟨i,c⟩,hi⟩ := hg
  obtain ⟨⟨j,d⟩,hj⟩ := hh
  refine ⟨(j+(if d then -i else i),xor c d),fun x y => ?_⟩
  change h (g x) - h (g y) = _
  rw [hj,hi]
  cases c <;> cases d <;> simp [orient,spin_add,reflection_spin]

theorem symm (hg : Parallel n g) : Parallel n g.symm := by
  obtain ⟨⟨i,c⟩,hi⟩ := hg
  refine ⟨(if c then i else -i,c),fun x y => ?_⟩
  have e := hi (g.symm x) (g.symm y)
  rw [IsometryEquiv.apply_symm_apply,IsometryEquiv.apply_symm_apply] at e
  rw [e]
  cases c <;> simp [orient,reflection_spin]

theorem powers (hg : Parallel n g) (t : ℕ) : Parallel n (g^t) := by
  induction t with
  | zero => rw [pow_zero]; exact one
  | succ t ih => rw [pow_succ']; exact ih.trans hg

theorem translation (hg : Parallel n g) :
    ∃ k : ℕ, 0 < k ∧ ∃ v : Plane, ∀ x, (g^k) x = x+v := by
  choose f hf using fun i => hg.powers i
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog h : i < j generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (not_lt.mp h) hij.symm)
  refine ⟨j-i,Nat.sub_pos_of_lt h,(g^(j-i)) 0,fun x => sub_eq_iff_eq_add.mp ?_⟩
  have eq (x y : Plane) : (g^j) x - (g^j) y = (g^i) x - (g^i) y := by rw [hf,hf,he]
  have e := eq ((g^i)⁻¹ x) ((g^i)⁻¹ 0)
  rw [← Nat.sub_add_cancel h.le,pow_add] at e
  simpa only [IsometryEquiv.mul_apply,IsometryEquiv.apply_inv_self,sub_zero] using e

end Parallel

theorem Steps.source_parallel (D : Steps a b) (x : Node b) (t : Label a) :
    Parallel (a*b) (D.source x t) := by
  have hb : Parallel (a*b) (base a x) := (Parallel.slide _).trans (Parallel.rotate _)
  have hc : Parallel (a*b) (branch b t.2) := by
    unfold branch
    apply (Parallel.rotate _).trans
    split
    · exact Parallel.reflection
    exact Parallel.one
  have hg : Parallel (a*b) D.G := (Parallel.slide _).trans (Parallel.rotate _)
  apply hb.trans
  unfold Steps.slot
  split
  · exact hc
  exact hc.trans hg.symm

end RegularDissection.Blocks
