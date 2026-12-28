import RegularDissection.StrictTurn28
import RegularDissection.StrictPerm28

open Finset
noncomputable section
namespace RegularDissection.Frame.Central
open Direct Schedule
variable (G : Diagram) {m : ℕ} [NeZero m] {u : Fin m → ℂ → ℝ}

theorem symm_rows {b : ℝ} (hp : G.p ∣ m) (i : ℤ) (x : ℂ)
    (original : ∀ j : Fin m,
      (∑ a ∈ labels m G.p (j.val+i), u a (G.rot j.val x)) = b) :
    (∑ a ∈ labels m G.p i, symm G u a x) = b := by
  unfold symm
  rw [← mul_sum,sum_comm]
  have e (j : Fin m) :
      (∑ a ∈ labels m G.p i, u (j+a) (G.rot j.val x)) = b :=
    (rotated_row hp j i (fun a => u a (G.rot j.val x))).trans (original j)
  rw [sum_congr rfl (fun j _ => e j),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne m)]

theorem symm_cols {b : ℝ} (hq : G.q ∣ m) (ht : (m:ℝ)*G.t=2*Real.pi) (i : ℤ) (x : ℂ)
    (original : ∀ j : Fin m,
      (∑ a ∈ labels m G.q (j.val+i), u a (G.rot j.val x-ray G.z G.t a.val)) = b) :
    (∑ a ∈ labels m G.q i, symm G u a (x-ray G.z G.t a.val)) = b := by
  unfold symm
  rw [← mul_sum,sum_comm]
  have e (j : Fin m) :
      (∑ a ∈ labels m G.q i, u (j+a) (G.rot j.val (x-ray G.z G.t a.val))) = b := by
    simp_rw [G.rot_sub,ray_add G ht]
    exact (rotated_row hq j i (fun a => u a (G.rot j.val x-ray G.z G.t a.val))).trans
      (original j)
  rw [sum_congr rfl (fun j _ => e j),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne m)]

end RegularDissection.Frame.Central
