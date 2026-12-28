import RegularDissection.CentralKernel28

open MeasureTheory Metric
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central

def gaps (D : Set ℂ) (f : ℂ → ℝ) : Set ℝ :=
  {t | ∃ y ∈ D, ∃ z ∈ D, f y - f z = t}

def spread (D : Set ℂ) (f : ℂ → ℝ) : ℝ := sSup (gaps D f)
def osc (r : ℝ) (f : ℂ → ℝ) (x : ℂ) : ℝ := spread (ball x r) f

variable {D : Set ℂ} {f : ℂ → ℝ} {M r c : ℝ}

theorem gaps_nonempty (h : D.Nonempty) (f : ℂ → ℝ) : (gaps D f).Nonempty := by
  obtain ⟨x,hx⟩ := h
  exact ⟨_,x,hx,x,hx,rfl⟩

theorem gaps_bound (D : Set ℂ) (hf : ∀ x, |f x| ≤ M) : BddAbove (gaps D f) := by
  refine ⟨2*M,?_⟩
  rintro _ ⟨y,_,z,_,rfl⟩
  linarith [(abs_le.mp (hf y)).2,(abs_le.mp (hf z)).1]

theorem gap (hf : ∀ x, |f x| ≤ M) {y z : ℂ} (hy : y ∈ D) (hz : z ∈ D) :
    f y - f z ≤ spread D f := le_csSup (gaps_bound D hf) ⟨y,hy,z,hz,rfl⟩

theorem spread_nonneg (h : D.Nonempty) (hf : ∀ x, |f x| ≤ M) :
    0 ≤ spread D f := by
  obtain ⟨x,hx⟩ := h
  simpa only [sub_self] using gap hf hx hx

theorem spread_le (h : D.Nonempty) (a : ∀ y ∈ D, ∀ z ∈ D, f y-f z ≤ c) :
    spread D f ≤ c := by
  refine csSup_le (gaps_nonempty h f) ?_
  rintro _ ⟨y,hy,z,hz,rfl⟩
  exact a y hy z hz

theorem witness (h : D.Nonempty) (a : c < spread D f) :
    ∃ y ∈ D, ∃ z ∈ D, c < f y - f z := by
  obtain ⟨_,⟨y,hy,z,hz,rfl⟩,b⟩ := exists_lt_of_lt_csSup (gaps_nonempty h f) a
  exact ⟨y,hy,z,hz,b⟩

/-- No measurability of the input function is required. -/
theorem osc_measurable (hr : 0 < r) (hf : ∀ x, |f x| ≤ M) : Measurable (osc r f) := by
  apply measurable_of_Ioi
  intro t
  apply IsOpen.measurableSet
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨y,hy,z,hz,h⟩ := witness (f:=f) (c:=t) (D:=ball x r) (nonempty_ball.mpr hr) hx
  refine ⟨ball y r ∩ ball z r,?_,isOpen_ball.inter isOpen_ball,
    mem_ball_comm.mp hy,mem_ball_comm.mp hz⟩
  intro a ha
  exact h.trans_le (gap (D:=ball a r) hf (mem_ball_comm.mp ha.1) (mem_ball_comm.mp ha.2))

end RegularDissection.Frame.Central
