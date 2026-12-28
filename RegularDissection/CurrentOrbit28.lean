import RegularDissection.CurrentSigned28

open OddFour (Flat Rule)
open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.IntegerPath
open Direct Central.Schedule
variable {G : Diagram} {m : ℕ} [NeZero m]

theorem Simple.compose {f : ℂ → ℤ} (h : Simple f) {w : ℂ → ℂ} (a : Flat w) :
    Simple (fun x => f (w x)) := by
  induction h with
  | atom h => exact .atom (h.comp a)
  | add _ _ l r => exact .add l r
  | neg _ l => exact .neg l

theorem simple_sum {ι : Type*} [Fintype ι] (f : ι → ℂ → ℤ)
    (h : ∀ i, Simple (f i)) : Simple (fun x => ∑ i, f i x) := by
  suffices t : ∀ I : Finset ι, Simple (fun x => ∑ i ∈ I, f i x) from t _
  intro I
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Simple.zero
  | @insert a I ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

/-- Sum (without division) over the rotations. -/
def spread (G : Diagram) (f : Fin m → ℂ → ℤ) (a : Fin m) (x : ℂ) : ℤ :=
  ∑ j : Fin m, f (j+a) (G.rot j.val x)

def orbit (G : Diagram) (m : ℕ) (R : Sheet) (i : ℤ) (x : ℂ) : ℤ :=
  ∑ j : Fin m, R (j.val+i) (G.rot j.val x)

omit [NeZero m] in
theorem spread_simple {f : Fin m → ℂ → ℤ} (h : ∀ a, Simple (f a)) (a : Fin m) :
    Simple (spread G f a) :=
  simple_sum (fun j : Fin m => fun x => f (j+a) (G.rot j.val x))
    (fun j => (h (j+a)).compose (Flat.id.mul _))

omit [NeZero m] in
theorem Cycle.rot_sum (c : Cycle G m) (i j : Fin m) (x : ℂ) :
    G.rot i.val (G.rot j.val x) = G.rot (i+j).val x := by
  rw [← G.rot_shift]
  have z : G.z ≠ 0 := norm_pos_iff.mp (G.hs.trans_le G.len)
  have v := circle_period (G:=G) c.turn _ _ (circle_diff i j)
  unfold ray at v
  unfold Diagram.rot
  rw [mul_left_cancel₀ z v]

theorem Cycle.spread_fixed (c : Cycle G m) (f : Fin m → ℂ → ℤ)
    (j a : Fin m) (x : ℂ) : spread G f (j+a) (G.rot j.val x)=spread G f a x := by
  unfold spread
  simp_rw [c.rot_sum,← add_assoc]
  exact Equiv.sum_comp (Equiv.addRight j) (fun i => f (i+a) (G.rot i.val x))

theorem Cycle.spread_rows (c : Cycle G m) {R : Sheet} {f : Fin m → ℂ → ℤ}
    (row : ∀ i x, (∑ a ∈ labels m G.p i, f a x)=R i x) (i : ℤ) (x : ℂ) :
    (∑ a ∈ labels m G.p i, spread G f a x)=orbit G m R i x := by
  unfold spread orbit
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [← row]
  have r := rotated_row c.hp j i (fun a => (f a (G.rot j.val x):ℝ))
  exact_mod_cast r

theorem Cycle.spread_cols (c : Cycle G m) {D : Sheet} {f : Fin m → ℂ → ℤ}
    (col : ∀ i x, (∑ a ∈ labels m G.q i, f a (x-ray G.z G.t a.val))=D i x) (i : ℤ) (x : ℂ) :
    (∑ a ∈ labels m G.q i, spread G f a (x-ray G.z G.t a.val))=orbit G m D i x := by
  unfold spread orbit
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [← col]
  simp_rw [G.rot_sub,Central.ray_add G c.turn]
  have r := rotated_row c.hq j i (fun a => (f a (G.rot j.val x-ray G.z G.t a.val):ℝ))
  exact_mod_cast r

end RegularDissection.Frame.IntegerPath
