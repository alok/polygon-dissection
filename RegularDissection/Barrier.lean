import OddFour.Local
import Mathlib.Tactic.Linarith

/-! Local counting in a regular graph of arbitrary positive degree.
The finite copy graph, its Tutte barrier and the two deleted darts are
the original OddFour.Copies construction. We replace the degree-four
cut estimate by one additional edge above the common degree. -/

open SimpleGraph Set Function OddFour.Copies
namespace RegularDissection.Matching
variable {V I : Type*} {X E : SimpleGraph V} {A : Set E.Dart} {d m : ℕ} {S T : Set V}

/-- Cuts need only be tested on crossing edges whose endpoints both
have a neighbour of their own colour. -/
def CutBound (X : SimpleGraph V) (d : ℕ) (S T : Set V) : Prop :=
  ∀ U : Set V, ∀ x ∈ S, ∀ y ∈ S, x ∈ U → y ∉ U → X.Adj x y →
    (∃ z ∈ U, X.Adj x z) → (∃ z ∉ U, X.Adj y z) → d+1 ≤ (exits X U T).ncard

theorem slots (hpos : 0 < d) [Fintype I] (U : I → Set V) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    {T : Set V} (ht : T.Finite) (hdeg : ∀ v, (X.neighborSet v).ncard = d) :
    ∑ i, (exits X (U i) T).ncard ≤ d*T.ncard := by
  classical
  let _ := ht.fintype
  have fn (x : V) : (X.neighborSet x).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hdeg]; exact hpos.ne')
  let _ (v : T) : Finite (X.neighborSet v) := (fn v).to_subtype
  let f (e : Σ i, exits X (U i) T) : Σ y : T, X.neighborSet y :=
    ⟨⟨e.2.val.2,e.2.prop.2.2.2⟩,⟨e.2.val.1,e.2.prop.2.1.symm⟩⟩
  have hf : Injective f := by
    rintro ⟨i,⟨⟨a,b⟩,hab⟩⟩ ⟨j,⟨⟨c,d⟩,hcd⟩⟩ he
    have e₁ : a = c := congrArg (fun e => e.2.val) he
    have e₂ : b = d := congrArg (fun e => e.1.val) he
    subst c d
    have : i = j := by
      by_contra h
      exact Set.disjoint_left.mp (hd h) hab.1 hcd.1
    subst j
    rfl
  let _ : Finite (Σ i, exits X (U i) T) := Finite.of_injective _ hf
  let _ (i : I) : Finite (exits X (U i) T) :=
    Finite.of_injective (Sigma.mk (β := fun j => ↥(exits X (U j) T)) i) (by simp [Injective])
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma,Nat.card_sigma] at h
  simpa [Nat.card_coe_set_eq,hdeg,Nat.mul_comm,← Nat.card_eq_fintype_card] using h

variable (B : Barrier X A)

/-- Propagate from another projection until the last exit from this one.
This formulation avoids making a choice of a shortest path. -/
theorem large_exits (hpos : 0 < d) (hdeg : ∀ v, (X.neighborSet v).ncard = d)
    (hs : Spreads X S) (hcut : CutBound X d S T) {i e : B.cut} (hne : i ≠ e)
    (hd : i.val.snd ∈ S) (he : e.val.snd ∈ S) (hn : (B.region i).Nontrivial) :
    d+1 ≤ (exits X (B.region i) T).ncard := by
  by_contra h
  let P (y : V) := y ∉ B.region i ∧ ∃ z ∉ B.region i, X.Adj y z
  have step : ∀ y ∈ S, ∀ x ∈ S, X.Adj y x → P y → P x := by
    intro y hy x hx hxy hp
    refine ⟨fun hi => h (hcut _ x hx y hy hi hp.1 hxy.symm (B.linked i hn x hi) hp.2),
      y,hp.1,hxy.symm⟩
  have hp : P e.val.snd := by
    obtain ⟨z,hz⟩ := Set.nonempty_of_ncard_ne_zero (s := X.neighborSet e.val.snd)
      (by rw [hdeg]; exact hpos.ne')
    exact ⟨fun hh => Set.disjoint_left.mp (B.apart _ _ hne) hh (B.start e),
      z,fun hh => B.no_cross hne hh (X.mem_neighborSet _ _ |>.mp hz).symm,hz⟩
  exact (hs P step _ he hp _ hd).1 (B.start i)

theorem single_exits (hdeg : ∀ v, (X.neighborSet v).ncard = d)
    (i : B.cut) (hd : X.neighborSet i.val.snd ⊆ T) (h : (B.region i).Subsingleton) :
    d ≤ (exits X (B.region i) T).ncard := by
  have eq : exits X (B.region i) T = Prod.mk i.val.snd '' X.neighborSet i.val.snd := by
    ext ⟨x,y⟩
    constructor
    · intro he
      have heq : x = i.val.snd := h he.1 (B.start i)
      subst x
      exact ⟨y,he.2.1,rfl⟩
    · rintro ⟨z,hz,hh⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      exact ⟨B.start i,hz,fun hy => (X.mem_neighborSet _ _ |>.mp hz).ne (h (B.start i) hy),hd hz⟩
  rw [eq,ncard_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2),hdeg]

/-- Count a finite family of different regions meeting the smaller ball `S`.
The large set `T` contains all the neighbours of `S`. -/
theorem counts (hpos : 0 < d) [Finite I] (f : I ↪ B.cut) (hi : 2 ≤ Nat.card I)
    (hf : ∀ i, (f i).val.snd ∈ S) (ht : T.Finite)
    (hstep : ∀ x ∈ S, X.neighborSet x ⊆ T)
    (hdeg : ∀ v, (X.neighborSet v).ncard = d) (hs : Spreads X S)
    (hcut : CutBound X d S T) (hg : Gain X m) :
    ∃ u v : ℕ, u + v = Nat.card I ∧ d*u + (d+1)*v ≤ d*(T ∩ B.vacant).ncard ∧
      (m+1)*u ≤ m*(T ∩ B.vacant).ncard := by
  classical
  let _ := Fintype.ofFinite I
  let single (i : I) := (B.region (f i)).Subsingleton
  let U := Finset.univ.filter single
  let W := Finset.univ.filter (fun i => ¬ single i)
  have hT := ht.inter_of_left B.vacant
  have hcard : U.card + W.card = Nat.card I := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not single
  refine ⟨U.card,W.card,hcard,?_,?_⟩
  · have hcap := slots (X := X) hpos (fun i => B.region (f i))
      (fun _ _ h => B.apart _ _ (f.injective.ne h)) hT hdeg
    have low : (∑ i, if single i then d else d+1) ≤
        ∑ i, (exits X (B.region (f i)) (T ∩ B.vacant)).ncard := by
      apply Finset.sum_le_sum
      intro i _
      rw [B.restrict_exits]
      split
      · rename_i h
        exact single_exits B hdeg _ (hstep _ (hf i)) h
      · rename_i h
        have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by rwa [← Nat.card_eq_fintype_card])
        obtain ⟨j,hj⟩ := exists_ne i
        exact large_exits B hpos hdeg hs hcut (f.injective.ne hj.symm) (hf i) (hf j)
          (by by_contra he; exact h (not_nontrivial_iff.mp he))
    have hh : d*U.card + (d+1)*W.card ≤ d*(T ∩ B.vacant).ncard := by
      simpa only [Finset.sum_ite,Finset.sum_const,smul_eq_mul,U,W,Nat.mul_comm] using low.trans hcap
    exact hh
  · let g (i : U) := (f i.val).val.snd
    have hinj : Injective g := by
      intro i j he
      by_contra h
      have hn := f.injective.ne (show i.val ≠ j.val from fun e => h (Subtype.ext e))
      have h₁ : g i ∈ B.region (f i.val) := B.start _
      rw [he] at h₁
      exact Set.disjoint_left.mp (B.apart _ _ hn) h₁ (B.start _)
    have hN : ∀ x ∈ range g, X.neighborSet x ⊆ T ∩ B.vacant := by
      rintro _ ⟨i,rfl⟩
      exact subset_inter (hstep _ (hf i.val))
        (B.singleton_neighbors (Finset.mem_filter.mp i.prop).2)
    have hind : ∀ x ∈ range g, ∀ y ∈ range g, ¬ X.Adj x y := by
      rintro x hx _ ⟨i,rfl⟩ he
      exact B.not_vacant (f i.val) (hN x hx he).2
    have h := hg _ _ (Set.finite_range g) hT hind hN
    rw [ncard_range_of_injective hinj] at h
    simpa using h

/-- The original integer-growth lemma still applies, with a weaker rate. -/
theorem growth {u v x y : ℕ} (h : u+v = x+2) (hc : d*u + (d+1)*v ≤ d*y)
    (hi : (m+1)*u ≤ m*y) :
    (3*((d+1)*(m+1))+3)*(x+2) ≤ (3*((d+1)*(m+1))+2)*y := by
  rw [← h]
  have hb : ((d+1)*(m+1))*(u+v) + y ≤ ((d+1)*(m+1))*y := by
    calc
      _ = (m+1)*(d*u + (d+1)*v) + (m+1)*u + y := by ring
      _ ≤ (m+1)*(d*y) + m*y + y :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hc) hi) le_rfl
      _ = _ := by ring
  have hl : u + v ≤ y :=
    Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans hb) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  linarith

end RegularDissection.Matching
