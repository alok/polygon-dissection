import RegularDissection.Rays

/-! In a colouring with finitely many crossing edges, subtract the
componentwise constant colour at infinity. The remaining support is finite. -/
open Set Filter OddFour.Copies
open scoped Fin.NatCast

namespace RegularDissection.Matching.Layers
variable {b : ℕ} [NeZero b] {A ι : Type*} [AddCommGroup A] (L : Layers A ι b)
  {U : Set (A × Fin b)} {u v : A}

private theorem forward_agree (h : (exits L.graph U univ).Finite) (j : Fin b) (i : ι) :
    ∀ᶠ x in cofinite, (x,j) ∈ U ↔ (x+L.moves j i,j+1) ∈ U := by
  let f := fun x : A => ((x,j), L.forward (x,j) i)
  let g := fun x : A => (L.forward (x,j) i,(x,j))
  have hf : Function.Injective f := fun _ _ e => congrArg (fun z => z.1.1) e
  have hg : Function.Injective g := fun _ _ e => congrArg (fun z => z.2.1) e
  filter_upwards [hf.tendsto_cofinite.eventually h.eventually_cofinite_notMem,
    hg.tendsto_cofinite.eventually h.eventually_cofinite_notMem] with x hx hy
  exact ⟨fun hm => by_contradiction fun e => hx ⟨hm,L.adjacent _ _,e,mem_univ _⟩,
    fun hm => by_contradiction fun e => hy ⟨hm,(L.adjacent _ _).symm,e,mem_univ _⟩⟩

private theorem translate_test {p : A → Prop} (a : A) (h : ∀ᶠ x in cofinite, p x) :
    ∀ᶠ x in cofinite, p (x+a) :=
  (show Function.Injective (fun x : A => x+a) from fun _ _ e => add_right_cancel e).tendsto_cofinite.eventually h

/-- Every difference of steps at the initial layer acts by translation
on every layer, except at finitely many changes of colour. -/
theorem along_difference (h : (exits L.graph U univ).Finite)
    (i k : ι) (j : Fin b) : ∀ᶠ x in cofinite,
    (x,j) ∈ U ↔ (x + (L.moves 0 i - L.moves 0 k),j) ∈ U := by
  let w := L.moves 0 i - L.moves 0 k
  let P (j : Fin b) := ∀ᶠ x in cofinite, (x,j) ∈ U ↔ (x+w,j) ∈ U
  have hz : P 0 := by
    filter_upwards [L.forward_agree h 0 i,translate_test w (L.forward_agree h 0 k)] with x hx hy
    rw [show x+w+L.moves 0 k = x+L.moves 0 i by unfold w; rw [add_assoc,sub_add_cancel]] at hy
    exact hx.trans hy.symm
  have hs (r : Fin b) (hr : P r) : P (r+1) := by
    let a := L.moves r i
    have ha := L.forward_agree h r i
    filter_upwards [translate_test (-a) hr,translate_test (-a) ha,
      translate_test (-a+w) ha] with x hx hy hz
    rw [← add_assoc x (-a) w,add_right_comm (x + -a) w,show x + -a + L.moves r i = x by
      rw [add_assoc,show L.moves r i = a from rfl,neg_add_cancel,add_zero]] at hz
    rw [show x + -a + L.moves r i = x by
      rw [add_assoc,show L.moves r i = a from rfl,neg_add_cancel,add_zero]] at hy
    exact hy.symm.trans (hx.trans hz)
  have hnat (t : ℕ) : P (t : Fin b) := by
    induction t with
    | zero => simpa using hz
    | succ t ih => rw [Nat.cast_succ]; exact hs _ ih
  simpa only [Fin.cast_val_eq_self] using hnat j.val

/-- A pair of independent differences at one layer suffices. -/
def TwoDirections : Prop := ∃ i j k : ι,
  Independent (L.moves 0 i - L.moves 0 k) (L.moves 0 j - L.moves 0 k)

def tailSet (u : A) (U : Set (A × Fin b)) : Set (A × Fin b) :=
  {x | atInfinity u (fun y => (y,x.2) ∈ U) x.1}

theorem finite_defect (h : (exits L.graph U univ).Finite) (hd : L.TwoDirections) :
    ∃ W : Set (A × Fin b),
      (∀ x y, L.graph.Adj x y → (x ∈ W ↔ y ∈ W)) ∧
      {x | ¬(x ∈ U ↔ x ∈ W)}.Finite := by
  obtain ⟨i,j,k,hi⟩ := hd
  let a := L.moves 0 i - L.moves 0 k
  let W := tailSet a U
  have move (x : A × Fin b) (t : ι) : x ∈ W ↔ L.forward x t ∈ W :=
    hi.transport (p := fun y => (y,x.2) ∈ U) (q := fun y => (y,x.2+1) ∈ U)
      (L.moves x.2 t) (L.forward_agree h x.2 t) x.1
  refine ⟨W,?_,?_⟩
  · rintro x y (⟨t,rfl⟩|⟨t,rfl⟩)
    · exact move x t
    exact (move y t).symm
  let D (r : Fin b) := {x : A | ¬((x,r) ∈ U ↔ (x,r) ∈ W)}
  have hf (r : Fin b) : (D r).Finite :=
    eventually_cofinite.mp (hi.finite_changes (p := fun x => (x,r) ∈ U)
      (L.along_difference h i k r) (L.along_difference h j k r))
  apply (finite_iUnion (fun r => (hf r).image (fun x => (x,r)))).subset
  rintro ⟨x,r⟩ hx
  exact mem_iUnion.mpr ⟨r,x,hx,rfl⟩

end RegularDissection.Matching.Layers
