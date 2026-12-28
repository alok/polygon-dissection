import RegularDissection.FrameRPoints
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
open scoped Classical
namespace RegularDissection.Frame

variable {ι α : Type*} [Fintype ι]

/-- For symmetric centres the two errors from clipping at the given height
    have nonpositive sum. The exceptional centres pay one half-height extra. -/
theorem paired_bound28 (τ : Equiv.Perm ι) (L p e : ι → ℝ) {R B : ℝ}
    (hr : 0 ≤ R) (he : (∑ i, e i) ≤ B)
    (hp : ∀ i, p i + p (τ i) ≤ 0)
    (hl : ∀ i, L i ≤ R + p i + R * e i) :
    (∑ i, L i) ≤ ((Fintype.card ι : ℝ) + B) * R := by
  have h : (∑ i, (p i + p (τ i))) ≤ 0 :=
    sum_nonpos fun i _ => hp i
  rw [sum_add_distrib, Equiv.sum_comp τ p] at h
  have hs : (∑ i, L i) ≤ ∑ i, (R + p i + R * e i) :=
    sum_le_sum fun i _ => hl i
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum] at hs
  linarith only [hs, h, mul_le_mul_of_nonneg_left he hr]

theorem paired_heights28 (τ : Equiv.Perm ι) (L p e : ι → ℝ) {R : ℝ}
    (hr : 0 ≤ R) (he : (∑ i, e i) ≤ 2)
    (hp : ∀ i, p i + p (τ i) ≤ 0)
    (hl : ∀ i, L i ≤ R + p i + R * e i) :
    (∑ i, L i) ≤ ((Fintype.card ι : ℝ) + 2) * R :=
  paired_bound28 τ L p e hr he hp hl

/-- Count each admissible starting point once for every centre for which
    it is possible. Columns may be shifted independently between centres. -/
theorem sum_strip_counts28 (S : ι → Finset α) (x v : ι → α → ℝ)
    (a b L : ι → ℝ) {X d W B : ℝ}
    (hX : 0 < X) (hd : 0 < d) (hw : 0 ≤ W) (hl : ∀ i, 0 ≤ L i)
    (ht : (∑ i, L i) ≤ B)
    (hx : ∀ i, ∀ j ∈ S i, ∀ k ∈ S i, x i j ≠ x i k → X ≤ |x i j - x i k|)
    (hv : ∀ i, ∀ j ∈ S i, ∀ k ∈ S i, x i j = x i k → j ≠ k → d ≤ |v i j - v i k|)
    (hy : ∀ i, ∀ j ∈ S i, a i ≤ v i j ∧ v i j ≤ a i + L i)
    (hz : ∀ i, ∀ j ∈ S i, b i ≤ x i j ∧ x i j ≤ b i + W) :
    (∑ i, ((S i).card : ℝ)) * d * X ≤
      (B + (Fintype.card ι : ℝ) * d) * (W + X) := by
  have h (i : ι) : ((S i).card : ℝ) * d * X ≤ (L i + d) * (W + X) := by
    have hu := strip_counts (S := S i) (s := 0) (a := a i) (b := b i)
      (x := x i) (v := v i) hX hd (hl i) hw (hx i) (hv i) (hy i)
      (fun j hj => by simpa using hz i j hj)
    rw [abs_zero, zero_mul, add_zero, ← add_mul] at hu
    exact hu
  calc
    _ = ∑ i, ((S i).card : ℝ) * d * X := by rw [sum_mul, sum_mul]
    _ ≤ ∑ i, (L i + d) * (W + X) := sum_le_sum fun i _ => h i
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add ht le_rfl)
        (add_nonneg hw hX.le)

end RegularDissection.Frame
