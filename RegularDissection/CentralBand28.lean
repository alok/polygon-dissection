import RegularDissection.CentralArea28

open MeasureTheory Metric
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
variable {ι : Type*} {I : Finset ι} {p q : ι → ℂ} {w s : ℝ} {W : Set ℂ} {E : ι → Set ℂ}

def weight (E : ι → Set ℂ) (s : ℝ) (i : ι) := volume.real (E i)/area s

theorem Cells.total (h : Cells I p w W E) (s : ℝ) :
    ∑ i ∈ I, weight E s i = volume.real W / area s := by
  unfold weight
  rw [← Finset.sum_div,← h.area_sum (Finset.Subset.refl I),h.partition]

theorem Cells.band (h : Cells I p w W E) (hs : 0 < s) (hw : 0 ≤ w)
    {x z : ℂ} (dist : ∀ i, ‖x+q i‖ = ‖p i-z‖) :
    let b := Z I (weight E s) q (closedBall 0 s) x
    b*s^2 ≤ (s+w)^2 ∧
    (w ≤ s → closedBall z (s-w) ⊆ W → (s-w)^2 ≤ b*s^2) := by
  intro b
  have tri (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  let J := I.filter fun i => x+q i ∈ closedBall 0 s
  let A := ⋃ i ∈ J, E i
  have incl : J ⊆ I := Finset.filter_subset _ _
  have m (i) : x+q i ∈ closedBall 0 s ↔ ‖p i-z‖ ≤ s := by
    rw [mem_closedBall,dist_zero_right,dist]
  have out : A ⊆ closedBall z (s+w) := by
    intro u hu
    obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp hu
    have a := (m i).mp (Finset.mem_filter.mp hi).2
    have c := h.near i (incl hi) u he
    rw [mem_closedBall,dist_eq_norm]
    linarith only [a,c,tri (u:ℂ) (p i) z,norm_sub_rev u (p i)]
  have cut : b = volume.real A / area s := by
    rw [show volume.real A = _ from h.area_sum incl,Finset.sum_div]
    exact (Finset.sum_filter (s:=I) (p:=fun i => x+q i ∈ closedBall 0 s)
      (f:=weight E s)).symm
  have mul : b*s^2*volume.real (ball (0:ℂ) 1) = volume.real A := by
    rw [mul_assoc,← disk_area 0 hs.le,cut]
    exact div_mul_cancel₀ _ (area_pos hs).ne'
  have c : 0 < volume.real (ball (0:ℂ) 1) := by
    simpa only [area,disk_area _ (by norm_num : (0:ℝ) ≤ 1),one_pow,one_mul]
      using area_pos (by norm_num : (0:ℝ) < 1)
  constructor
  · apply (mul_le_mul_iff_of_pos_right c).mp
    rw [mul,← disk_area z (by positivity : 0 ≤ s+w)]
    exact measureReal_mono out (measure_closedBall_lt_top).ne
  · intro t inside
    apply (mul_le_mul_iff_of_pos_right c).mp
    rw [mul,← disk_area z (sub_nonneg.mpr t)]
    refine measureReal_mono ?_ ((measure_mono out).trans_lt (measure_closedBall_lt_top)).ne
    intro u hu
    have g := inside hu
    rw [← h.partition] at g
    obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp g
    refine Set.mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,(m i).mpr ?_⟩,he⟩
    rw [mem_closedBall,dist_eq_norm] at hu
    linarith only [tri (p i) u z,hu,h.near i hi u he]

end RegularDissection.Frame.Central
