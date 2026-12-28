import RegularDissection.SevenEdges
import RegularDissection.ScaledSupport

noncomputable section
open Set Filter Pentagon
open OddFour (Polygonal)
open OddFour.Triangle (region_polygonal)
open scoped Classical ComplexConjugate
namespace RegularDissection.Seven
open Glide Unified

def pt (r : ℂ) (x : Seed) :=
  x.a*(conj r)^2+x.b*conj r+x.c+x.d*r+x.e*r^2

def tile (r : ℂ) (x : Tr) := face (pt r x.1) (pt r x.2.1) (pt r x.2.2)

def shape (r : ℂ) (Q : List Tr) : Set Plane := ⋃ x : {x // x ∈ Q}, tile r x.val

def mass (r : ℂ) : List Tr → Weight
  | [] => 0
  | x::xs => mark (tile r x) + mass r xs

def positive (r : ℂ) (Q : List Tr) :=
  ∀ x ∈ Q, 0 < side (pt r x.1) (pt r x.2.1) (pt r x.2.2)

variable {r : ℂ} {Q : List Tr}

theorem support (r : ℂ) (Q : List Tr) (p : Plane) : 0 < mass r Q p ↔ p ∈ shape r Q := by
  have hm : 0 < mass r Q p ↔ ∃ x ∈ Q, p ∈ tile r x := by
    induction Q with
    | nil => simp [mass]
    | cons x xs ih =>
      simp only [mass,Pi.add_apply,Nat.add_pos_iff_pos_or_pos,ih,mark_apply,
        List.mem_cons,or_and_right,exists_or,exists_eq_left]
      split <;> simp_all
  simpa [shape] using hm

theorem solid (h : positive r Q) (hne : Q ≠ []) : Polygonal (shape r Q) := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
  let _ : Nonempty {x // x ∈ Q} := ⟨⟨x,hx⟩⟩
  apply polygonal_union
  rintro ⟨y,hy⟩
  exact region_polygonal (by rw [to_side]; exact h y hy)

theorem read_triangle (r : ℂ) (E : ℂ → ℂ → ℤ) (f : Seed → V) (x : Tr) :
    trace r E (triangle f x) =
      loop E (val r (f x.1)) (val r (f x.2.1)) (val r (f x.2.2)) := by
  simp [trace,read,triangle,loop,add_assoc]

theorem read_flip {E : ℂ → ℂ → ℤ} (he : ∀ a b, E a b = -E b a) (r : ℂ)
    (L : List Seg) : trace r E (L.map Prod.swap) = -trace r E L := by
  induction L with
  | nil => simp [trace]
  | cons s t ih =>
    simp only [trace,List.map_cons,List.sum_cons]
    change read r E s.swap + trace r E (t.map Prod.swap) = -(read r E s + trace r E t)
    rw [ih,read,read,Prod.fst_swap,Prod.snd_swap,he (val r s.2)]
    abel

/-- The same motion acts on every triangle. The argument is independent
of the combinatorics of their union. -/
theorem moved {f : Seed → V} {F : ℂ → ℂ} {g : Motion} {u : ℝ}
    {A : ℂ → ℂ} (h : positive r Q) (hf : ∀ x, A (val r (f x)) = F (pt r x))
    (hg : ∀ z, g (complexToPlane z) = complexToPlane (F z))
    (hl : SideMap F u) (hu : u ≠ 0) :
    ∀ᶠ p in residual Plane,
      trace r (pull A (crossing (complexToPlane.symm p))) (Q.flatMap (triangle f)) =
        sign u * (2 * (mass r Q (g.symm p):ℤ)) := by
  have hi (p : Plane) : F (complexToPlane.symm (g.symm p)) = complexToPlane.symm p := by
    apply complexToPlane.injective
    rw [← hg,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,
      IsometryEquiv.apply_symm_apply]
  induction Q with
  | nil => simp [trace,mass]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht : positive r xs := fun y hy => h y (List.mem_cons_of_mem _ hy)
    filter_upwards [image_count hx hl (g := g.symm) hi hu,ih ht] with p hp he
    rw [List.flatMap_cons,trace_append,he,read_triangle,mass,Pi.add_apply,Nat.cast_add,tile]
    simp only [loop,pull,hf] at hp ⊢
    rw [hp]; ring

end RegularDissection.Seven
