import RegularDissection.CenterPolygon28

open OddFour (Rule Flat)
open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.IntegerPath
open Central.Schedule Direct

def mark (U : ℂ → Prop) (x : ℂ) : ℤ := if U x then 1 else 0

/-- Finite integer linear combinations of sets cut out by affine tests. -/
inductive Simple : (ℂ → ℤ) → Prop
  | atom {U : ℂ → Prop} (h : Rule U) : Simple (mark U)
  | add {f g} (a : Simple f) (b : Simple g) : Simple (f+g)
  | neg {f} (a : Simple f) : Simple (-f)

theorem Simple.zero : Simple 0 := by
  convert Simple.atom (Rule.const False) using 1
  funext x
  simp [mark]

theorem Simple.bound {f} (a : Simple f) : ∃ N : ℤ, ∀ x, |f x| ≤ N := by
  induction a with
  | atom _ =>
    refine ⟨1,fun x => ?_⟩
    unfold mark
    split <;> norm_num
  | add _ _ p q =>
    obtain ⟨M,h⟩ := p
    obtain ⟨N,k⟩ := q
    exact ⟨M+N,fun x => (abs_add_le _ _).trans (add_le_add (h x) (k x))⟩
  | neg _ p =>
    obtain ⟨M,h⟩ := p
    exact ⟨M,fun x => by simpa using h x⟩

theorem Simple.test {f} (a : Simple f) (n : ℤ) : Rule (fun x => f x = n) := by
  induction a generalizing n with
  | atom h =>
    apply ((h.both (Rule.const ((1:ℤ)=n))).either (h.neg.both (Rule.const ((0:ℤ)=n)))).congr
    intro x
    unfold mark
    split <;> tauto
  | neg _ p =>
    exact (p (-n)).congr (fun x => by simp [neg_eq_iff_eq_neg])
  | @add f g a _ p q =>
    obtain ⟨M,h⟩ := a.bound
    have t := Rule.some_index (fun i : ↥(Icc (-M) M) => (p i.val).both (q (n-i.val)))
    apply t.congr
    intro x
    rw [Pi.add_apply]
    constructor
    · rintro ⟨i,hf,hg⟩
      omega
    intro eq
    exact ⟨⟨f x,mem_Icc.mpr (abs_le.mp (h x))⟩,rfl,by dsimp; omega⟩

abbrev Sheet := ℤ → ℂ → ℤ
def stamp (p : ℕ) (U : ℂ → Prop) (i : ℤ) (t : ℂ) : Sheet :=
  fun j x => if (p:ℤ) ∣ i-j then mark U (x-t) else 0

def Has (G : Diagram) (m : ℕ) (R C : Sheet) : Prop :=
  ∃ f : Fin m → ℂ → ℤ, (∀ a, Simple (f a)) ∧
    (∀ a x, f a x ≠ 0 → G.active a.val x) ∧
    (∀ i x, (∑ a ∈ labels m G.p i, f a x) = R i x) ∧
    (∀ i y, (∑ a ∈ labels m G.q i, f a (y-ray G.z G.t a.val)) = C i y)

variable {G : Diagram} {m : ℕ} {R T C D : Sheet}

theorem Has.zero : Has G m 0 0 :=
  ⟨0,fun _ => Simple.zero,by simp,by simp,by simp⟩

theorem Has.add (h : Has G m R C) (k : Has G m T D) : Has G m (R+T) (C+D) := by
  obtain ⟨f,a,b,r,c⟩ := h
  obtain ⟨g,a',b',t,d⟩ := k
  refine ⟨f+g,fun j => (a j).add (a' j),?_,?_,?_⟩
  · intro j x nz
    by_cases hf : f j x = 0
    · exact b' j x (by simpa [hf] using nz)
    exact b j x hf
  · intro i x
    simp only [Pi.add_apply,sum_add_distrib,r,t]
  intro i x
  simp only [Pi.add_apply,sum_add_distrib,c,d]

theorem Has.neg (h : Has G m R C) : Has G m (-R) (-C) := by
  obtain ⟨f,a,b,r,c⟩ := h
  refine ⟨-f,fun j => (a j).neg,fun j x nz => b j x (by simpa using nz),?_,?_⟩
  · intro i x
    simp only [Pi.neg_apply,sum_neg_distrib,r]
  intro i x
  simp only [Pi.neg_apply,sum_neg_distrib,c]

theorem Has.sub (h : Has G m R C) (k : Has G m T D) : Has G m (R-T) (C-D) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

end RegularDissection.Frame.IntegerPath
