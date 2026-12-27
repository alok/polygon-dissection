import RegularDissection.PhaseMoves

/-! A vertex gives distinct steps and an integral period without any field
approximation. -/
noncomputable section
open Pentagon
open OddFour (vertex)
namespace RegularDissection.Blocks.Phase
variable {a b : ℕ} [NeZero a] [NeZero b] (p : Phase a b)

omit [NeZero b] in
theorem point_ne : p.point ≠ 0 := by rw [point_ray]; exact ray.nonzero _

theorem distinct : Function.Injective (vector a b p.point) := by
  rintro ⟨i,t⟩ ⟨j,u⟩ he
  have h := congrArg (spin (-low a p.l)) he
  change p.action p.l (i,t) = p.action p.l (j,u) at h
  rw [action_ray,action_ray,Wedge.normal,Wedge.normal] at h
  have hh := ray.injective h
  have hd : 2*(b:ℤ) ∣ 2*(↑(a*b):ℤ) := ⟨a,by push_cast; ring⟩
  have hc : p.angle p.l t ≡ p.angle p.l u [ZMOD 2*b] := by
    obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp ((hh.of_dvd hd))
    refine Int.modEq_iff_add_fac.mpr ⟨k+i.val-j.val,?_⟩
    linarith
  have htu : t = u := by
    cases t <;> cases u
    · rfl
    · exact (p.separate p.l hc).elim
    · exact (p.separate p.l hc.symm).elim
    rfl
  subst u
  have hz : (if t then reverse (a*b) p.point else p.point) ≠ 0 := by
    split
    · simpa [reverse] using p.point_ne
    exact p.point_ne
  exact Prod.ext (high_injective (spin_injective hz he)) rfl

def system : Steps a b := ⟨p.rows,p.layers,p.odd,p.point,p.distinct⟩

theorem orbit_zero : ∑ i : Fin a, spin (high b i) p.point = 0 := by
  let y := ∑ i : Fin a, spin (high b i) p.point
  let j : Fin a := ⟨1,p.rows⟩
  have he : spin (high b j) y = spin (0 : Fin (a*b)) y := by
    rw [spin_zero]
    unfold y
    simp only [map_sum,← spin_add,← high_add]
    exact Equiv.sum_comp (Equiv.addLeft j) (fun i => spin (high b i) p.point)
  by_contra hv
  have hj : j = 0 := high_injective ((spin_injective hv he).trans high_zero.symm)
  exact Nat.one_ne_zero (congrArg Fin.val hj)

theorem period : p.system.VertexPeriod a := by
  let D := p.system
  have hs (S : Finset (Fin a)) : D.Movable (∑ i ∈ S, (D.v - spin (high b i) D.v)) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Steps.Movable.zero
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]; exact (D.commutator i).add ih
  have h := hs Finset.univ
  change D.Movable (∑ i : Fin a, (p.point - spin (high b i) p.point)) at h
  rw [Finset.sum_sub_distrib,orbit_zero,sub_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at h
  have he : spin (low a p.l) (vertex (a*b) 0) = p.point := by
    rw [point,OddFour.vertex_root,OddFour.vertex_root,spin_complex,Fin.val_zero,pow_zero,mul_one]
  rw [← he] at h
  have h' := h.rotate (-low a p.l)
  rw [map_nsmul,spin_neg_spin] at h'
  exact h'

end RegularDissection.Blocks.Phase
