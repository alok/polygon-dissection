import RegularDissection.Barrier

/-! An odd degree above one can be reduced in a bounded ball.
Only the internal darts are replaced. Remaining degrees need not be
bounded by three. -/

open SimpleGraph Set OddFour OddFour.Copies

namespace RegularDissection.Matching
variable {V : Type*} {X E F : SimpleGraph V} {x : V} {m d j : ℕ} {r : ℕ → ℕ}

/-- Subtract two selected darts at the centre. The surviving matching
projects to a smaller graph, or Tutte gives the original barrier. -/
private theorem alternative [Finite E.Dart] (hEX : E ≤ X)
    (hx : 3 ≤ (E.neighborSet x).ncard) :
    (∃ F : SimpleGraph V, F ≤ X ∧ F.support ⊆ E.support ∧
      (F.neighborSet x).ncard + 2 ≤ (E.neighborSet x).ncard ∧
      ∀ y, ∃ k : ℕ, (E.neighborSet y).ncard = (F.neighborSet y).ncard + 2*k) ∨
    ∃ A : Set E.Dart, A.ncard = 2 ∧ (∀ d ∈ A, d.fst = x) ∧ Nonempty (Barrier X A) := by
  classical
  obtain ⟨A,ha,hA⟩ := Set.exists_subset_card_eq (s := {d : E.Dart | d.fst = x})
    (show 2 ≤ _ by rw [supply]; omega)
  have hax : ∀ d ∈ A, d.fst = x := fun _ hd => ha hd
  by_cases h : ∃ M : (graph X A).Subgraph, M.IsPerfectMatching
  · obtain ⟨F,hF,hs,hk⟩ := project_graph h
    refine Or.inl ⟨F,hF,hs,?_,?_⟩
    · obtain ⟨k,hk⟩ := hk x
      rw [remaining hA hax x, hk]
      simp
    intro y
    obtain ⟨k,hk⟩ := hk y
    rw [remaining hA hax y,hk]
    split
    · exact ⟨k+1, by omega⟩
    · exact ⟨k, by omega⟩
  exact Or.inr ⟨A,hA,hax,barrier_of_failure hEX hA h⟩

/-- The only size requirement is on the last ball in this chain. -/
structure Chain (X : SimpleGraph V) (x : V) (d m j : ℕ) (r : ℕ → ℕ) : Prop where
  pos : 0 < d
  room : ∀ i < j, r i + 2 ≤ r (i+1)
  steps : 0 < j
  degree : ∀ v, (X.neighborSet v).ncard = d
  gain : Gain X m
  cut : ∀ i < j, CutBound X d (disk X x (r i + 1)) (disk X x (r (i+1)))
  finite : (disk X x (r j+1)).Finite
  gap : (3*((d+1)*(m+1))+2)^j * (disk X x (r j)).ncard < 2*(3*((d+1)*(m+1))+3)^j

/-- Isolated vertices on the outer sphere do not matter. -/
theorem Chain.reduce_internal (H : Chain X x d m j r)
    (hE : E ≤ X) (hs : E.support ⊆ disk X x (r j+1)) (hx : 3 ≤ (E.neighborSet x).ncard)
    (hpos : ∀ y ∈ disk X x (r j), 0 < (E.neighborSet y).ncard) :
    ∃ F : SimpleGraph V, F ≤ X ∧ F.support ⊆ E.support ∧ (F.neighborSet x).ncard + 2 ≤ (E.neighborSet x).ncard ∧
      ∀ y, ∃ k : ℕ, (E.neighborSet y).ncard = (F.neighborSet y).ncard + 2*k := by
  classical
  let _ := finite_darts H.finite hs
  rcases alternative hE hx with h | ⟨A,hA,hax,⟨B⟩⟩
  · exact h
  let N (i : ℕ) := (disk X x (r i) ∩ B.vacant).ncard
  have fin := H.finite.subset (enlarge (Nat.le_succ (r j)))
  have hv : N j ≤ (disk X x (r j)).ncard := ncard_le_ncard inter_subset_left fin
  apply False.elim (H.gap.not_ge (le_trans (finite_growth_lower_bound H.steps (N := N) ?_)
    (Nat.mul_le_mul_left _ hv)))
  intro i hi
  have mono : MonotoneOn r (Iic j) := monotoneOn_of_le_succ ordConnected_Iic
    fun k _ _ hk => (Nat.le_add_right _ _).trans (H.room k hk)
  have below {k : ℕ} (hk : k ≤ j) : r k ≤ r j :=
    mono (mem_Iic.mpr hk) (mem_Iic.mpr le_rfl) hk
  have hp (y : V) (hy : y ∈ disk X x (r i)) : ∃ d : E.Dart, d.fst = y ∧ d ∉ A := by
    have hh := remaining hA hax y
    have hpos' := hpos y (enlarge (below hi.le) hy)
    have hne : {d : ↑(Aᶜ) | d.val.fst = y}.ncard ≠ 0 := by
      intro hzero
      rw [hzero,zero_add] at hh
      split at hh
      · subst y; omega
      · exact hpos'.ne' hh
    obtain ⟨d,hd⟩ := Set.nonempty_of_ncard_ne_zero hne
    exact ⟨d.val,hd,d.prop⟩
  obtain ⟨f,hf⟩ := B.select hax center_mem hp
  have hc : Nat.card (↥(disk X x (r i) ∩ B.vacant) ⊕ ↥A) = N i + 2 := by
    let _ : Finite ↥(disk X x (r i) ∩ B.vacant) :=
      ((fin.subset (enlarge (below hi.le))).inter_of_left B.vacant).to_subtype
    rw [Nat.card_sum,Nat.card_coe_set_eq A,hA]
    rfl
  let _ : Finite (↥(disk X x (r i) ∩ B.vacant) ⊕ ↥A) := Finite.of_injective f f.injective
  have hcount := counts B H.pos f (by rw [hc]; exact Nat.le_add_left _ _) (fun i => step (hf i) (hE (f i).val.adj))
    (fin.subset (enlarge (below hi))) (fun _ hy _ he => enlarge (H.room i hi) (step hy he))
    H.degree (disk_spreads X x _) (H.cut i hi) H.gain
  rw [hc] at hcount
  obtain ⟨u,v,hu,he,hv⟩ := hcount
  exact growth hu he hv

def Reduces (X E F : SimpleGraph V) (x : V) (R : ℕ) : Prop :=
  F ≤ X ∧ (F.neighborSet x).ncard + 2 ≤ (E.neighborSet x).ncard ∧
  (∀ y, ∃ k : ℕ, (E.neighborSet y).ncard = (F.neighborSet y).ncard + 2*k) ∧
  ∀ a b, ¬ (a ∈ disk X x R ∧ b ∈ disk X x R) → (F.Adj a b ↔ E.Adj a b)

theorem Chain.local_reduction (H : Chain X x d m j r)
    (hE : E ≤ X) (hx : 3 ≤ (E.neighborSet x).ncard)
    (hpos : ∀ y ∈ disk X x (r j), 0 < (E.neighborSet y).ncard) :
    ∃ F : SimpleGraph V, Reduces X E F x (r j+1) := by
  let S := disk X x (r j+1)
  let D := inside E S
  have hd : D ≤ X := fun _ _ h => hE h.1
  have full (y : V) (hy : y ∈ disk X x (r j)) : D.neighborSet y = E.neighborSet y :=
    inside_full (enlarge (Nat.le_succ _) hy) (fun _ he => step hy (hE he))
  have hc := full x center_mem
  obtain ⟨F,hF,hsub,hxF,hdeg⟩ := H.reduce_internal hd inside_support (by rw [hc]; exact hx)
    (fun y hy => by rw [full y hy]; exact hpos y hy)
  have hf : F.support ⊆ S := hsub.trans inside_support
  have eq : patch E D S = E := by
    ext a b
    change (E.Adj a b ∧ a ∈ S ∧ b ∈ S) ∨
      (E.Adj a b ∧ ¬ (E.Adj a b ∧ a ∈ S ∧ b ∈ S)) ↔ E.Adj a b
    tauto
  have deg (y : V) : ∃ k : ℕ, (E.neighborSet y).ncard =
      ((patch E F S).neighborSet y).ncard + 2*k := by
    have hfin : (X.neighborSet y).Finite := Set.finite_of_ncard_ne_zero (by rw [H.degree]; exact H.pos.ne')
    have h₁ := patch_count hE hd (S := S) inside_support y hfin
    rw [eq] at h₁
    obtain ⟨k,hk⟩ := hdeg y
    exact ⟨k,by rw [h₁,hk,patch_count hE hF hf y hfin,add_right_comm]⟩
  refine ⟨patch E F S, sup_le hF (le_trans sdiff_le hE),?_,deg,fun _ _ h => patch_out hf h⟩
  have hfin : (X.neighborSet x).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [H.degree]; exact H.pos.ne')
  have ha := patch_count hE hd (S := S) inside_support x hfin
  rw [eq,hc] at ha
  rw [patch_count hE hF hf x hfin]
  rw [hc] at hxF
  omega

/-- A polynomial volume estimate suffices to choose the same radius everywhere. -/
theorem uniform {k l : ℕ} (hp : 0 < d) (hl : 2 ≤ l)
    (hdeg : ∀ v, (X.neighborSet v).ncard = d) (hg : Gain X m)
    (hcut : ∀ x t, CutBound X d (disk X x (t+1)) (disk X x (t+l)))
    (hf : ∀ x t, (disk X x t).Finite)
    (hv : ∀ x t, (disk X x t).ncard ≤ k*(2*t+1)^k) :
    ∃ R, ∀ (E : SimpleGraph V) (x : V), E ≤ X → 3 ≤ (E.neighborSet x).ncard →
      (∀ y ∈ disk X x R, 0 < (E.neighborSet y).ncard) →
      ∃ F : SimpleGraph V, Reduces X E F x R := by
  obtain ⟨j,hj,hv'⟩ := exists_forbidden_radius ((d+1)*(m+1)) k l
  refine ⟨j*l+1,?_⟩
  intro E x hE hx hpos
  have H : Chain X x d m j (fun i => i*l) :=
    ⟨hp,fun _ _ => by rw [Nat.succ_mul]; omega, hj,hdeg,hg,
     fun i _ => by rw [Nat.succ_mul]; exact hcut _ _, hf _ _,
     lt_of_le_of_lt (Nat.mul_le_mul_left _ (hv x _)) hv'⟩
  exact H.local_reduction hE hx fun y hy => hpos _ (enlarge (Nat.le_succ _) hy)

end RegularDissection.Matching
