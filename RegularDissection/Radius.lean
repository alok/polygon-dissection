import RegularDissection.GlobalCut
import OddFour.Basic

/-! Passing from finite cuts to a finite radius at a vertex. Colours
outside the component of the vertex play no role. -/

open Set Filter SimpleGraph OddFour.Copies
open scoped Topology Classical
namespace RegularDissection.Matching
variable {V : Type*} {X : SimpleGraph V} {x : V} {d : ℕ}

def Crossing (X : SimpleGraph V) (x : V) (U : Set V) : Prop :=
  x ∈ U ∧ ∃ y z w, X.Adj x y ∧ X.Adj x z ∧ X.Adj y w ∧ y ∉ U ∧ z ∈ U ∧ w ∉ U

def Witness (X : SimpleGraph V) (x : V) (d r : ℕ) (U : Set V) : Prop :=
  ∃ s ⊆ exits X U (disk X x r), s.Finite ∧ s.ncard = d+1

theorem Witness.mono {U : Set V} {r t : ℕ} (h : Witness X x d r U) (hle : r ≤ t) :
    Witness X x d t U := by
  obtain ⟨s,hs,hf,hc⟩ := h
  exact ⟨s,fun e he => (show e ∈ exits X U (disk X x r) from hs he).imp_right
    (fun a => ⟨a.1,a.2.1,enlarge hle a.2.2⟩),hf,hc⟩

theorem GlobalCut.witness (h : GlobalCut X d) {U : Set V} (hc : Crossing X x U) :
    ∃ r, Witness X x d r U := by
  let C := {y | ∃ r, y ∈ disk X x r}
  let S := U ∩ C
  have step' {a b} (ha : a ∈ C) (he : X.Adj a b) : b ∈ C := by
    obtain ⟨r,hr⟩ := ha
    exact ⟨r+1,step hr he⟩
  have hx : x ∈ C := ⟨0,center_mem⟩
  have hex : ∃ s ⊆ exits X S univ, s.Finite ∧ s.ncard = d+1 := by
    rcases (exits X S univ).infinite_or_finite with hi|hf
    · exact hi.exists_subset_ncard_eq _
    apply Set.exists_subset_ncard_eq
    by_contra! hle
    obtain ⟨hxu,y,z,w,hy,hz,hw,hyu,hzu,hwu⟩ := hc
    exact h S hf (by omega) x y ⟨hxu,hx⟩ (fun e => hyu e.1) hy
      ⟨z,⟨hzu,step' hx hz⟩,hz⟩ ⟨w,fun e => hwu e.1,hw⟩
  obtain ⟨s,hs,hf,hc'⟩ := hex
  let _ := hf.fintype
  have reaches (e : s) : e.val.2 ∈ C :=
    step' (hs e.prop).1.2 (hs e.prop).2.1
  choose r hr using (show ∀ e : s, ∃ r, e.val.2 ∈ disk X x r from reaches)
  refine ⟨Finset.univ.sup r,s,?_,hf,hc'⟩
  intro e he
  obtain ⟨⟨hu,he'⟩,ha,hn,_⟩ := hs he
  refine ⟨hu,ha,fun h => hn ⟨h,step' he' ha⟩,?_⟩
  exact enlarge (Finset.le_sup (f := r) (Finset.mem_univ ⟨e,he⟩)) (hr ⟨e,he⟩)

private theorem same (m : V → Fin 2) (x : V) : ∀ᶠ m' in 𝓝 m, m' x = m x := by
  exact ((continuous_apply x : Continuous (fun f : V → Fin 2 => f x)).tendsto m)
    ((isOpen_discrete {m x}).mem_nhds (mem_singleton (m x)))

theorem GlobalCut.radius (h : GlobalCut X d) (x : V) (hf : ∀ t, (disk X x t).Finite) :
    ∃ r, ∀ U, Crossing X x U → Witness X x d r U := by
  let C (m : V → Fin 2) := {v | m v = 1}
  let Good (r : ℕ) := {m | Crossing X x (C m) → Witness X x d r (C m)}
  have ho (r : ℕ) : IsOpen (Good r) := by
    rw [isOpen_iff_mem_nhds]
    intro m hm
    have hs : ∀ᶠ f in 𝓝 m, ∀ z ∈ disk X x (r+2), f z = m z :=
      (hf _).eventually_all.mpr fun z _ => same m z
    refine hs.mono ?_
    intro f he hc
    have agree {z} (hz : z ∈ disk X x (r+2)) : z ∈ C f ↔ z ∈ C m := by
      simp only [C,mem_ofPred_eq,he z hz]
    obtain ⟨hx,y,z,w,hy,hz,hw,hy',hz',hw'⟩ := hc
    have bx : x ∈ disk X x r := center_mem
    have by' := step bx hy
    have cc : Crossing X x (C m) :=
      ⟨(agree center_mem).mp hx,y,z,w,hy,hz,hw,
        (agree (enlarge (Nat.le_succ _) by')).not.mp hy',
        (agree (enlarge (Nat.le_succ _) (step bx hz))).mp hz',
        (agree (step by' hw)).not.mp hw'⟩
    obtain ⟨s,hsub,hfin,hcard⟩ := hm cc
    refine ⟨s,?_,hfin,hcard⟩
    intro e he
    obtain ⟨hu,ha,hn,hb⟩ := hsub he
    exact ⟨(agree (enlarge (Nat.le_succ _) (step hb ha.symm))).mpr hu,ha,
      (agree (enlarge (Nat.le_add_right _ _) hb)).not.mpr hn,hb⟩
  have hc : univ ⊆ ⋃ r, Good r := by
    intro m _
    by_cases h' : Crossing X x (C m)
    · obtain ⟨r,hr⟩ := h.witness h'
      exact mem_iUnion.mpr ⟨r,fun _ => hr⟩
    exact mem_iUnion.mpr ⟨0,fun e => (h' e).elim⟩
  have hm : Monotone Good := fun _ _ hle _ hi e => (hi e).mono hle
  obtain ⟨r,hr⟩ := isCompact_univ.elim_directed_cover Good ho hc hm.directed_le
  refine ⟨r,?_⟩
  intro U
  let m : V → Fin 2 := fun x => if x ∈ U then 1 else 0
  have he : C m = U := by ext v; simp [C,m]
  rw [← he]
  exact hr (mem_univ m)

end RegularDissection.Matching
