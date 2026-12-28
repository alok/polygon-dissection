import RegularDissection.StrictTail28

open MeasureTheory Finset Filter
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m : ℕ} {R : Schedule G} {f : Fin m → ℂ → ℝ} {P : ℝ}

/-- The same error bound works over the entire, unbounded plane. -/
theorem Routed.tail (h : R.Routed f P) :
    ∃ D : ℝ, ∀ n : ℕ, ∀ a b,
      |R.correction f a b - ∑ i ∈ range (n+1), R.row f (hit m a b) i| ≤ D * 0.7^n := by
  obtain ⟨M,C,sv,lim,maj⟩ := h.envelope
  let t := (40000/9801)*(2:ℝ)^R.start / volume.real (body G)
  refine ⟨t*((80/3)*C),?_⟩
  intro n a b
  have eq : ∑ i ∈ range (n+1), R.allowance M C i =
      t * ∑ i ∈ range (n+1), (2:ℝ)^i * ceiling G M C i * volume.real (R.region i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold allowance t
    rw [pow_add]
    ring
  refine (unused sv (h.absolute a b).1 (maj a b) (range (n+1))).trans ?_
  rw [eq,R.weighted]
  refine (sub_le_sub lim le_rfl).trans ?_
  unfold amount t
  exact le_of_eq (by ring)

theorem Routed.uniform (h : R.Routed f P) {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, ∀ a b,
      |R.correction f a b - ∑ i ∈ range (n+1), R.row f (hit m a b) i| < δ := by
  obtain ⟨D,u⟩ := h.tail
  have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 0.7) (by norm_num)).const_mul D
  rw [mul_zero] at h0
  obtain ⟨n,hn⟩ := (h0.eventually (gt_mem_nhds hd)).exists
  exact ⟨n,fun a b => (u n a b).trans_lt hn⟩

end RegularDissection.Frame.Central.Schedule
