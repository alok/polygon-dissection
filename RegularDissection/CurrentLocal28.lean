import RegularDissection.CurrentRegular28

open MeasureTheory Finset
noncomputable section
namespace RegularDissection.Frame.Central
variable {α ι : Type*} [Fintype α] {r : α → ℂ} {p : ι → ℂ}

theorem balanced_at {f : α → ℂ → ℝ}
    (L : AddSubgroup ℂ) [DiscreteTopology L] {T : ℝ}
    (supp : ∀ a x, f a x ≠ 0 → ‖x‖ ≤ T) (x : ℂ)
    (ok : ∀ l : L, (∑ a, f a (x+l)) = ∑ a, f a (x+l-r a)) :
    (∑ a, periodSum L (f a) x) = ∑ a, periodSum L (f a) (x-r a) := by
  have fin (a) (x : ℂ) : Summable (fun l : L => f a (x+(l:ℂ))) := by
    obtain ⟨J,h⟩ := lattice_window L x 0 T
    apply summable_of_ne_finset_zero (s:=J)
    intro l hl
    by_contra q
    have p := h l hl 0 norm_zero.le
    rw [add_zero] at p
    exact p.not_ge (supp a _ q)
  unfold periodSum
  rw [← Summable.tsum_finsetSum (s:=univ) (f:=fun a (l : L) => f a (x+(l:ℂ)))
    (fun a _ => fin a x),← Summable.tsum_finsetSum (s:=univ)
      (f:=fun a (l : L) => f a (x-r a+(l:ℂ))) (fun a _ => fin a _)]
  apply tsum_congr
  intro l
  exact (ok l).trans (sum_congr rfl fun i _ => by rw [sub_add_eq_add_sub])

/-- For each a and i, use the oriented rectangle
    x → x+r a → x+r a-p i → x-p i → x, with coefficient w i a x.
    Connector cancellation at x only needs the original identity at x+L.
    The first and third approximate the given flow on the original edges.
    The total absolute weight on either kind of edge is bounded. -/
theorem rectangles_on {L : AddSubgroup ℂ} [DiscreteTopology L] [Countable L] {W : Set ℂ}
    (dense : DenseRange p) (dom : IsAddFundamentalDomain L W volume)
    (compact : IsCompact (closure W)) (meas : MeasurableSet W)
    {f : α → ℂ → ℝ} {M T : ℝ} (reg : ∀ a, AlmostContinuous (f a))
    (bound : ∀ a x, |f a x| ≤ M) (supp : ∀ a x, f a x ≠ 0 → ‖x‖ ≤ T)
    (zero : ∀ a, (∫ y, f a y) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ I : Finset ι, ∃ w : ι → α → ℂ → ℝ,
      (∀ i a x (l : L), w i a (x+l) = w i a x) ∧
      (∀ i x, (∀ l : L, (∑ a, f a (x+l)) = ∑ a, f a (x+l-r a)) →
          (∑ a, (w i a (x-r a) - w i a x)) = 0) ∧
      (∀ a x, |periodSum L (f a) x - ∑ i ∈ I, (w i a x - w i a (x+p i))| < δ) ∧
      (∀ a x, (∑ i ∈ I, (|w i a x| + |w i a (x+p i)|)) ≤ 2*C) ∧
      (∀ x, (∑ i ∈ I, ∑ a, (|w i a (x-r a)| + |w i a x|)) ≤ Fintype.card α * (2*C)) := by
  obtain ⟨C,hC,h⟩ := sheets L bound supp
  refine ⟨C,hC,?_⟩
  intro δ hd
  obtain ⟨I,μ,pos,mass,small⟩ := dense_mean dense dom compact meas reg bound supp hd
  let w (i : ι) (a : α) (x : ℂ) := μ i * periodSum L (f a) x
  have pair (a : α) (x y : ι → ℂ) :
      ∑ i ∈ I, (|w i a (x i)| + |w i a (y i)|) ≤ 2*C := by
    calc
      _ ≤ ∑ i ∈ I, μ i*(2*C) := by
        apply sum_le_sum
        intro i _
        unfold w
        rw [abs_mul,abs_mul,abs_of_nonneg (pos _),← mul_add,two_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add (h _ _) (h _ _)) (pos i)
      _ = _ := by rw [← sum_mul,mass,one_mul]
  refine ⟨I,w,?_,?_,?_,?_,?_⟩
  · intro i a x l
    rw [show w i a (x+l) = μ i * periodSum L (f a) (x+l) from rfl,period_add]
  · intro i x hbal
    unfold w
    rw [sum_sub_distrib,← mul_sum,← mul_sum,sub_eq_zero]
    exact congrArg (μ i * ·) (balanced_at L supp x hbal).symm
  · intro a x
    have e := small a x
    rw [zero,zero_div,sub_zero] at e
    unfold w
    rw [sum_sub_distrib,← sum_mul,mass,one_mul,sub_sub_cancel]
    exact e
  · intro a x
    exact pair a (fun _ => x) (fun i => x+p i)
  · intro x
    rw [sum_comm]
    refine (sum_le_sum (fun a _ => pair a (fun _ => x-r a) (fun _ => x))).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]

end RegularDissection.Frame.Central
