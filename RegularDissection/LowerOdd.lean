import RegularDissection.LayerRadius

/-! Lower the centre to degree one without enlarging the ball. -/

open Set SimpleGraph OddFour.Copies

namespace RegularDissection.Matching

theorem lower_odd {V : Type*} {X : SimpleGraph V} {R : ℕ}
    (h : ∀ (E : SimpleGraph V) (x : V), E ≤ X → 3 ≤ (E.neighborSet x).ncard →
      (∀ y ∈ disk X x R, 0 < (E.neighborSet y).ncard) →
      ∃ F : SimpleGraph V, Reduces X E F x R)
    (E : SimpleGraph V) (x : V) (hle : E ≤ X)
    (ho : ∀ y ∈ disk X x R, Odd (E.neighborSet y).ncard) :
    ∃ F : SimpleGraph V, Lowers X E F x R := by
  generalize he : (E.neighborSet x).ncard = n
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases hx : 3 ≤ (E.neighborSet x).ncard
    · obtain ⟨D,hd,hx',hdeg,hout⟩ := h E x hle hx (fun y hy => (ho y hy).pos)
      have hdo (y) (hy : y ∈ disk X x R) : Odd (D.neighborSet y).ncard := by
        obtain ⟨k,hk⟩ := hdeg y
        obtain ⟨m,hm⟩ := ho y hy
        exact ⟨m-k, by omega⟩
      obtain ⟨F,hf,hxF,hdeg',hout'⟩ := ih (D.neighborSet x).ncard (by omega) D hd hdo rfl
      refine ⟨F,hf,hxF,?_,fun a b hab => (hout' a b hab).trans (hout a b hab)⟩
      intro y
      obtain ⟨k,hk⟩ := hdeg y
      obtain ⟨l,hl⟩ := hdeg' y
      exact ⟨k+l,by omega⟩
    obtain ⟨m,hm⟩ := ho x center_mem
    exact ⟨E,hle,by omega,fun _ => ⟨0,by simp⟩,fun _ _ _ => Iff.rfl⟩

theorem Layers.lowering {A ι : Type*} [AddCommGroup A] [IsAddTorsionFree A]
    [Fintype ι] {b : ℕ} [NeZero b] (L : Layers A ι b) {m : ℕ}
    (hq : 3 ≤ Fintype.card ι) (hd : L.TwoDirections)
    (g : ℕ → Equiv.Perm (A × Fin b))
    (hadj : ∀ i < 2*m, ∀ x, L.graph.Adj (g i x) (g (i+1) x))
    (hclose : ∀ x, L.graph.Adj (g 0 x) (g (2*m) x)) :
    ∃ R, ∀ (E : SimpleGraph (A × Fin b)) (x : A × Fin b),
      E ≤ L.graph → (∀ y ∈ disk L.graph x R, Odd (E.neighborSet y).ncard) →
      ∃ F : SimpleGraph (A × Fin b), Lowers L.graph E F x R := by
  obtain ⟨R,hR⟩ := L.reduction hq hd g hadj hclose
  exact ⟨R,lower_odd hR⟩

end RegularDissection.Matching
