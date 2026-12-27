import RegularDissection.Peak
import Mathlib.Order.Filter.Cofinite

/-! A two-colouring with only finitely many changes in two independent
directions agrees with its value at infinity off a finite set. -/

open Set Filter

namespace RegularDissection.Matching
variable {A : Type*} [AddCommGroup A] {u v : A}

/-- Two directions generating a copy of the integer grid. -/
def Independent (u v : A) := Function.Injective (fun t : ℕ × ℕ => t.1 • u + t.2 • v)

/-- Colour along a ray, ignoring finitely many initial values. -/
def atInfinity (u : A) (p : A → Prop) (x : A) : Prop :=
  ∀ᶠ n : ℕ in cofinite, p (x + n • u)

namespace Independent
variable {p q : A → Prop}

theorem ray (h : Independent u v) (x : A) :
    Function.Injective (fun n : ℕ => x + n • u) := by
  intro i j he
  have ha : i • u = j • u := add_left_cancel he
  exact (Prod.mk.inj (show (i,0) = (j,0) from h (by dsimp; rw [ha]))).1

theorem transport (h : Independent u v) (a : A)
    (he : ∀ᶠ x in cofinite, p x ↔ q (x+a)) (x : A) :
    atInfinity u p x ↔ atInfinity u q (x+a) := by
  have hh := (h.ray x).tendsto_cofinite.eventually he
  apply eventually_congr
  filter_upwards [hh] with n hn
  rwa [add_right_comm]

private theorem hits {D : A → Prop} (x t : A) (h : D x)
    (he : ¬∀ n : ℕ, D (x + n • t)) :
    ∃ n : ℕ, D (x+n • t) ∧ ¬D (x+n • t+t) := by
  by_contra hn
  apply he
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc]
    exact by_contradiction fun e => hn ⟨n,ih,e⟩

theorem finite_changes (h : Independent u v)
    (hu : ∀ᶠ x in cofinite, p x ↔ p (x+u))
    (hv : ∀ᶠ x in cofinite, p x ↔ p (x+v)) :
    ∀ᶠ x in cofinite, p x ↔ atInfinity u p x := by
  let D (x : A) := ¬(p x ↔ atInfinity u p x)
  let B (a : A) := {x | ¬ (p x ↔ p (x+a))}
  have bu : (B u).Finite := eventually_cofinite.mp hu
  have bv : (B v).Finite := eventually_cofinite.mp hv
  have leave (x : A) (hx : D x) : ∃ n : ℕ, x + n • u ∈ B u := by
    by_contra hh
    have ht (n : ℕ) : p x ↔ p (x+n • u) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul,← add_assoc]
        exact ih.trans (not_not.mp fun e => hh ⟨n,e⟩)
    apply hx
    exact ⟨fun hp => Eventually.of_forall fun n => (ht n).mp hp,
      fun he => by obtain ⟨n,hn⟩ := he.exists; exact (ht n).mpr hn⟩
  have leave' (x : A) (hx : D x) : ∃ m : ℕ, x + m • v ∈ B v := by
    have hn : ¬∀ m : ℕ, D (x + m • v) := by
      intro hall
      choose n hn using fun m => leave _ (hall m)
      let f (m : ℕ) := x + m • v + n m • u
      have hi : Function.Injective f := by
        intro i j he
        have he' : n i • u + i • v = n j • u + j • v := by
          unfold f at he
          rw [add_assoc,add_assoc,add_comm (i • v),add_comm (j • v)] at he
          exact add_left_cancel he
        exact (Prod.mk.inj (show (n i,i) = (n j,j) from h he')).2
      exact infinite_range_of_injective hi (bu.subset (range_subset_iff.mpr hn))
    obtain ⟨m,hm,he⟩ := hits x v hx hn
    refine ⟨m,fun e => hm (e.trans ?_)⟩
    exact (not_not.mp he).trans (h.transport v hv _).symm
  choose n hn using fun x : {x | D x} => leave x.val x.prop
  choose m hm using fun x : {x | D x} => leave' x.val x.prop
  let f (x : {x | D x}) : B u × B v := (⟨_,hn x⟩,⟨_,hm x⟩)
  have hi : Function.Injective f := by
    intro x y he
    have ha : x.val + n x • u = y.val + n y • u := congrArg (fun z => z.1.val) he
    have hb : x.val + m x • v = y.val + m y • v := congrArg (fun z => z.2.val) he
    have hc : n x • u + m y • v = n y • u + m x • v := by
      apply add_left_cancel (a := x.val + y.val)
      rw [add_add_add_comm,ha,← hb]
      ac_rfl
    have hd := (Prod.mk.inj (show (n x,m y) = (n y,m x) from h hc)).1
    rw [hd] at ha
    exact Subtype.ext (add_right_cancel ha)
  let _ := bu.to_subtype
  let _ := bv.to_subtype
  exact eventually_cofinite.mpr (Set.finite_coe_iff.mp (Finite.of_injective f hi))

end Independent
end RegularDissection.Matching
