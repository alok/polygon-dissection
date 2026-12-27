import RegularDissection.FromCollar

/-! Pair the successive points of a finite family of chains. An arrow is
specified on a planar set, together with its incoming and outgoing layers. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Blocks
variable {ι : Type} {b : ℕ}

structure Arrows (b : ℕ) (ι : Type) where
  start : ι → Fin b
  stop : ι → Fin b
  send : ι → Motion
  cell : ι → Set Plane
  rule : ∀ i, PlaneRule (· ∈ cell i)

namespace Arrows
variable (A : Arrows b ι)

def incoming (P : ι → Set Plane) (j : Fin b) : Set Plane :=
  {x | ∃ i, A.stop i = j ∧ x ∈ A.send i '' P i}

def choose : ℕ → ι → Set Plane
  | 0, _ => ∅
  | k+1, i => A.cell i \ A.incoming (choose k) (A.start i)

theorem sub (k : ℕ) (i : ι) : A.choose k i ⊆ A.cell i := by
  cases k with
  | zero => exact empty_subset _
  | succ k => exact sdiff_subset

theorem decide [Finite ι] (k : ℕ) : ∀ i, PlaneRule (· ∈ A.choose k i) := by
  induction k with
  | zero => exact fun i => OddFour.Rule.const False
  | succ k ih =>
    intro i
    apply (A.rule i).both
    apply PlaneRule.neg
    exact PlaneRule.some (p := fun j x => A.stop j = A.start i ∧ x ∈ A.send j '' A.choose k j)
      fun j => PlaneRule.both (OddFour.Rule.const (A.stop j = A.start i))
        (rule_image (ih j) (A.send j))

structure Descent (φ : Fin b → Plane → ℝ) (l u ε : ℝ) : Prop where
  pos : 0 < ε
  lower : ∀ i x, x ∈ A.cell i → l ≤ φ (A.start i) x
  upper : ∀ i x, x ∈ A.cell i → φ (A.start i) x < u
  fall : ∀ i x, x ∈ A.cell i →
    φ (A.stop i) (A.send i x) + ε ≤ φ (A.start i) x

variable {A} {φ : Fin b → Plane → ℝ} {l u ε : ℝ}

theorem Descent.stable (h : A.Descent φ l u ε) (k : ℕ) (i : ι) (x : Plane)
    (hx : u - k*ε ≤ φ (A.start i) x) :
    x ∈ A.choose (k+1) i ↔ x ∈ A.choose k i := by
  induction k generalizing x i with
  | zero =>
    have he : x ∉ A.cell i := fun ho => by
      have := h.upper _ _ ho
      simp only [Nat.cast_zero,zero_mul,sub_zero] at hx
      linarith
    exact iff_of_false (fun hz => he (A.sub _ _ hz)) (fun hz => he (A.sub _ _ hz))
  | succ k ih =>
    have hi : x ∈ A.incoming (A.choose (k+1)) (A.start i) ↔
        x ∈ A.incoming (A.choose k) (A.start i) := by
      have hv (j : ι) (hj : A.stop j = A.start i) (y : Plane) (hy : y ∈ A.cell j)
          (he : A.send j y = x) : y ∈ A.choose (k+1) j ↔ y ∈ A.choose k j := by
        apply ih
        have hf := h.fall j y hy
        rw [hj,he] at hf
        rw [Nat.cast_succ] at hx
        linarith
      constructor
      · rintro ⟨j,hj,y,hy,he⟩
        exact ⟨j,hj,y,(hv j hj y (A.sub _ _ hy) he).mp hy,he⟩
      rintro ⟨j,hj,y,hy,he⟩
      exact ⟨j,hj,y,(hv j hj y (A.sub _ _ hy) he).mpr hy,he⟩
    exact and_congr_right fun _ => not_congr hi

theorem Descent.pair [Finite ι] (h : A.Descent φ l u ε) :
    ∃ P : ι → Set Plane, (∀ i, PlaneRule (· ∈ P i)) ∧
      ∀ i x, x ∈ P i ↔ x ∈ A.cell i ∧ x ∉ A.incoming P (A.start i) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((u-l)/ε)
  have ht := (div_lt_iff₀ h.pos).mp hk
  refine ⟨A.choose k,A.decide k,fun i x => ?_⟩
  by_cases he : x ∈ A.cell i
  · exact (h.stable k i x (by linarith [h.lower i x he])).symm
  exact iff_of_false (fun hz => he (A.sub _ _ hz)) (fun hz => he hz.1)

end Arrows
end RegularDissection.Blocks
