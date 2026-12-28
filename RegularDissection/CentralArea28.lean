import RegularDissection.CentralCells28
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory Metric
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central

def area (r : ℝ) := volume.real (closedBall (0:ℂ) r)

theorem disk_area (z : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (closedBall z s) = s^2*volume.real (ball (0:ℂ) 1) := by
  rw [Measure.addHaar_real_closedBall volume z hs]
  rw [Complex.finrank_real_complex]

theorem area_pos {s : ℝ} (hs : 0 < s) : 0 < area s := by
  unfold area
  rw [disk_area _ hs.le]
  apply mul_pos (by positivity)
  exact ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne'
    (measure_ball_lt_top).ne

variable {ι : Type*} {I J : Finset ι} {p : ι → ℂ} {w : ℝ} {W : Set ℂ} {E : ι → Set ℂ}

theorem Cells.area_sum (h : Cells I p w W E) (incl : J ⊆ I) :
    volume.real (⋃ i ∈ J, E i) = ∑ i ∈ J, volume.real (E i) := by
  have dh : Set.PairwiseDisjoint (↑J : Set ι) E := fun _ hi _ hj => h.separate (incl hi) (incl hj)
  refine measureReal_biUnion_finset dh
    (fun i hi => h.measurable i (incl hi)) ?_
  intro i hi
  have sub : E i ⊆ ball (p i) w := by
    intro z hz
    rw [mem_ball,dist_eq_norm,norm_sub_rev]
    exact h.near i (incl hi) _ hz
  exact (measure_mono sub).trans_lt (measure_ball_lt_top) |>.ne

end RegularDissection.Frame.Central
