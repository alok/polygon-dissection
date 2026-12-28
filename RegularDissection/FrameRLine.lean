import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
open scoped Classical
namespace RegularDissection.Frame

variable {ι : Type*} {s : Finset ι} {X K d a b : ℝ}

/-- Unordered points of one interval. -/
theorem line (x : ι → ℝ) (hX : 0 < X) (hl : 0 ≤ K)
    (hg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X ≤ |x i - x j|)
    (hw : ∀ i ∈ s, ∀ j ∈ s, x i - x j ≤ K) :
    (s.card:ℝ)*X ≤ K + X := by
  induction s using Finset.strongInductionOn generalizing K with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hn
    · simp only [he,card_empty,Nat.cast_zero,zero_mul]; linarith
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image x hn
    have ht (j) (hj : j ∈ s.erase i) : x i + X ≤ x j := by
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      have h := hg j hj' i hi hne
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin j hj'))] at h
      linarith
    have hcard : (s.card:ℝ) = (s.erase i).card + (1:ℝ) := by
      exact_mod_cast (card_erase_add_one hi).symm
    rw [hcard]
    rcases (s.erase i).eq_empty_or_nonempty with he|⟨j,hj⟩
    · simp only [he,card_empty,Nat.cast_zero]; linarith
    have hK : 0 ≤ K-X := by linarith [ht j hj,hw j (mem_of_mem_erase hj) i hi]
    have h := ih (s.erase i) (erase_ssubset hi) hK
      (fun u hu v hv => hg u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
      (fun u hu v hv => by linarith [hw u (mem_of_mem_erase hu) i hi,ht v hv])
    linarith

/-- Sweep by the greatest remaining left endpoint. The intervals are half open.
No integration, enumeration of columns, or lower count is needed. -/
theorem sweep (v : ι → ℝ) (hX : 0 < X) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hab : a ≤ b) (hv : ∀ i ∈ s, a ≤ v i ∧ v i ≤ b)
    (hcount : ∀ t : ℝ, ((s.filter fun i => v i ≤ t ∧ t < v i+d).card:ℝ)*X ≤ K) :
    (∑ i ∈ s, (min b (v i+d) - v i))*X ≤ (b-a)*K := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hn
    · rw [he,sum_empty,zero_mul]; exact mul_nonneg (sub_nonneg.mpr hab) hK
    obtain ⟨j,hj,hmax⟩ := s.exists_max_image v hn
    have hlow := ih (s.erase j) (erase_ssubset hj) (hv j hj).1
      (fun i hi => ⟨(hv i (mem_of_mem_erase hi)).1,hmax i (mem_of_mem_erase hi)⟩)
      (fun t => by
        apply le_trans _ (hcount t)
        apply mul_le_mul_of_nonneg_right _ hX.le
        exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (erase_subset _ _))))
    have hzero : min (v j) (v j+d) - v j = 0 := by
      rw [min_eq_left (by linarith),sub_self]
    have heq : (∑ i ∈ s, (min (v j) (v i+d) - v i)) =
        ∑ i ∈ s.erase j, (min (v j) (v i+d) - v i) := by
      rw [← sum_erase_add _ _ hj,hzero,add_zero]
    rw [← heq] at hlow
    have hh : (∑ i ∈ s, (min b (v i+d) - v i)) ≤
        (∑ i ∈ s, (min (v j) (v i+d) - v i)) +
          ∑ i ∈ s, if v i ≤ v j ∧ v j < v i+d then b-v j else 0 := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      by_cases h : v j < v i+d
      · rw [ite_eq_left ⟨hmax i hi,h⟩,min_eq_left h.le]
        linarith [min_le_left b (v i+d)]
      · have h' := le_of_not_gt h
        rw [ite_eq_right (fun he => h he.2),min_eq_right h',min_eq_right (h'.trans (hv j hj).2)]
        linarith
    rw [← sum_filter, sum_const,nsmul_eq_mul] at hh
    have hu := mul_le_mul_of_nonneg_left (hcount (v j)) (sub_nonneg.mpr (hv j hj).2)
    linarith [mul_le_mul_of_nonneg_right hh hX.le]

end RegularDissection.Frame
