import RegularDissection.WideChart
import Mathlib.NumberTheory.Niven

/-! Rotating the horizontal step by opposite angles produces a step
with irrational horizontal increment in every affine chart. -/
noncomputable section
open Pentagon Set
namespace RegularDissection.Bands

theorem irrational_angle {n : ℕ} (hn : 5 ≤ n) (hne : n ≠ 6) (q : ℚ) :
    Real.cos (2 * Real.pi / n) ≠ (q:ℝ) := by
  intro hh
  have hn' : (5 : ℚ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℚ) < n := by linarith
  have he : ((↑((2:ℚ)/n) : ℝ) * Real.pi) = 2 * Real.pi / n := by
    push_cast
    ring
  have hc := niven_angle_div_pi_eq (r := 2/(n:ℚ)) ⟨q,by rwa [he]⟩
    ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩
  have h₀ : (0:ℚ) < 2/(n:ℚ) := by positivity
  have h₁ : (2:ℚ)/n < 1/2 := (div_lt_iff₀ hp).mpr (by linarith)
  have hm : (2:ℚ)/n ≠ 1/3 := by
    intro h
    have := (div_eq_iff hp.ne').mp h
    exact hne (by exact_mod_cast (show (n:ℚ) = 6 by linarith))
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
  rcases hc with h|h|h|h|h <;> first | exact hm h | linarith

theorem two_spins {n : ℕ} [NeZero n] (i : Fin n) (u : Plane) :
    spin i u + spin (-i) u =
      (2*Real.cos (2 * Real.pi * (i.val:ℝ) / n)) • u := by
  have he : spin (-i) u = reflectIsometry (spin i (reflectIsometry u)) := by
    rw [reflect_spin,reflectIsometry_involutive]
  rw [he]
  apply Pentagon.Plane.ext <;> simp [spin] <;> ring

namespace Chart
variable {n : ℕ} [NeZero n] {F : Chart} {A : Plane}

theorem transverse_irrational (hn : 5 ≤ n) (hne : n ≠ 6) (he : east ∈ F.allowed n A) :
    ∃ v ∈ F.allowed n A, ∀ q : ℚ, v.1 ≠ (q:ℝ) := by
  obtain ⟨u,hu,hx⟩ := he
  let i : Fin n := ⟨1,by omega⟩
  by_contra! h
  obtain ⟨r,hr⟩ := h _ (F.mem_allowed (hu.rotate i))
  obtain ⟨s,hs⟩ := h _ (F.mem_allowed (hu.rotate (-i)))
  have hf := congrArg (fun z => (F.step z).1) (two_spins i u)
  rw [F.step_add,F.step_smul,Prod.fst_add,Prod.smul_fst,hr,hs,hx] at hf
  simp only [i,east,Nat.cast_one,mul_one,smul_eq_mul] at hf
  apply irrational_angle hn hne ((r+s)/2)
  push_cast
  linarith

theorem transverse (hn : 5 ≤ n) (hne : n ≠ 6) (he : east ∈ F.allowed n A) (m : ℕ) :
    ∃ v ∈ F.allowed n A, 0 < v.1 ∧
      ∀ k : ℕ, 0 < k → k < m → ∀ i : ℤ, (k • v).1 ≠ i := by
  obtain ⟨v,hv,hir⟩ := transverse_irrational hn hne he
  have hv₀ : v.1 ≠ 0 := by simpa using hir 0
  have hf (k : ℕ) (hk : 0 < k) (i : ℤ) : (k • v).1 ≠ i := by
    intro hi
    apply hir ((i:ℚ)/k)
    rw [Prod.smul_fst,nsmul_eq_mul] at hi
    push_cast
    rw [eq_div_iff (by positivity)]
    rwa [mul_comm]
  rcases lt_or_gt_of_ne hv₀ with ht|ht
  · obtain ⟨u,hu,rfl⟩ := hv
    refine ⟨-F.step u,⟨-u,hu.neg,F.step_neg _⟩,neg_pos.mpr ht,?_⟩
    intro k hk _ i hi
    apply hf k hk (-i)
    rw [smul_neg,Prod.fst_neg] at hi
    rw [Int.cast_neg,← hi,neg_neg]
  exact ⟨v,hv,ht,fun k hk _ => hf k hk⟩

end Chart
end RegularDissection.Bands
