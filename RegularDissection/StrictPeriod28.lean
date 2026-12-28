import RegularDissection.StrictLattice28
import RegularDissection.StrictSample28

open MeasureTheory Metric Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
variable {ι : Type*} {I : Finset ι} {p : ι → ℂ} {w M T : ℝ}
  {W : Set ℂ} {E : ι → Set ℂ} {f : ℂ → ℝ}

def periodSum (L : AddSubgroup ℂ) (f : ℂ → ℝ) (x : ℂ) := ∑' l : L, f (x+(l:ℂ))

theorem osc_outside (bound : ∀ x, |f x| ≤ M)
    (supp : ∀ x, f x ≠ 0 → ‖x‖ ≤ T) (hw : 0<w) {x : ℂ} (far : T+w < ‖x‖) :
    osc w f x = 0 := by
  have z (y : ℂ) (hy : y ∈ ball x w) : f y = 0 := by
    by_contra b
    rw [mem_ball,dist_comm,dist_eq_norm] at hy
    linarith only [far,hy,supp y b,(abs_le.mp (abs_norm_sub_norm_le x y)).2]
  apply le_antisymm _ (osc_nonneg hw bound x)
  apply spread_le (nonempty_ball.mpr hw)
  intro y hy v hv
  rw [z y hy,z v hv,sub_zero]

/-- A single planar estimate controls the periodization at *all*
    origins, with no factor counting sheets or paths. -/
theorem Cells.periodic_error (h : Cells I p w W E) (hw : 0<w)
    {L : AddSubgroup ℂ} [DiscreteTopology L] [Countable L]
    (dom : IsAddFundamentalDomain L W volume) (meas : MeasurableSet W)
    (bound : ∀ x, |f x| ≤ M) (supp : ∀ x, f x ≠ 0 → ‖x‖ ≤ T)
    (hf : Integrable f) (x : ℂ) :
    |(∑ i ∈ I, volume.real (E i) * periodSum L f (x+p i)) - ∫ y, f y|
      ≤ ∫ y, osc w f y := by
  obtain ⟨R,r⟩ := (I.finite_toSet.image (fun i => ‖p i‖)).bddAbove
  have ri (i) (hi : i ∈ I) : ‖p i‖ ≤ R := r ⟨i,hi,rfl⟩
  have rw' (y) (hy : y ∈ W) : ‖y‖ ≤ R+w := by
    rw [← h.partition] at hy
    obtain ⟨i,hi,e⟩ := Set.mem_iUnion₂.mp hy
    linarith only [h.near i hi y e,ri i hi,(abs_le.mp (abs_norm_sub_norm_le (p i) y)).1]
  obtain ⟨J,j⟩ := lattice_window L x (R+w) (T+w)
  have z (l : L) (hl : l ∉ J) (y) (hy : ‖y‖ ≤ R+w) : f (x+(l:ℂ)+y)=0 := by
    by_contra u
    linarith only [hw,supp _ u,j l hl y hy]
  have part (i) (hi : i ∈ I) :
      periodSum L f (x+p i) = ∑ l ∈ J, f (x+(l:ℂ)+p i) := by
    unfold periodSum
    simp_rw [add_right_comm x (p i)]
    exact tsum_eq_sum fun l hl => z _ hl _ (by linarith only [ri i hi,hw])
  have ho := supported_osc bound supp hw
  rw [tile_integral dom hf x (J:=J) (fun l hl y hy => z l hl y (rw' y hy)),
    tile_integral dom ho x (J:=J) (fun l hl y hy =>
      osc_outside bound supp hw (j l hl y (rw' y hy)))]
  have eq := sum_congr (s₁:=I) (s₂:=I) rfl (fun i hi =>
    congrArg (fun u => volume.real (E i)*u) (part i hi))
  simp only [mul_sum] at eq
  rw [eq,sum_comm,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => h.sample hw meas bound hf ho (x+l))

end RegularDissection.Frame.Central
