import RegularDissection.CentralConvex28
import RegularDissection.CentralBand28

open MeasureTheory Metric
open scoped Pointwise Classical
noncomputable section
namespace RegularDissection.Frame.Central
variable {ι : Type*} {I : Finset ι} {p q : ι → ℂ} {w r t : ℝ} {W B : Set ℂ} {E : ι → Set ℂ}

def mass (E : ι → Set ℂ) (B : Set ℂ) (i : ι) := volume.real (E i)/volume.real B

theorem compact_scale (h : IsCompact B) (t : ℝ) : IsCompact (t • B) :=
  h.image (show Continuous (fun x : ℂ => t • x) by fun_prop)

theorem Cells.all_mass (h : Cells I p w W E) (B : Set ℂ) :
    ∑ i ∈ I, mass E B i = volume.real W / volume.real B := by
  unfold mass
  rw [← Finset.sum_div,← h.area_sum (Finset.Subset.refl I),h.partition]

theorem Cells.sandwich (h : Cells I p w W E) (hb : IsCompact B) (cv : Convex ℝ B)
    (hr : 0 < r) (ball : closedBall 0 r ⊆ B)
    (ht : 0 < t) (lt : t ≤ 1) (hw : w ≤ t*r)
    {x z : ℂ} (align : ∀ i, x+q i ∈ B ↔ -z+p i ∈ B) :
    let b := Z I (mass E B) q B x
    b ≤ (1+t)^2 ∧ (centred z B ⊆ W → (1-t)^2 ≤ b) := by
  intro b
  let J := I.filter fun i => x+q i ∈ B
  let A := ⋃ i ∈ J, E i
  have incl : J ⊆ I := Finset.filter_subset _ _
  have pos : 0 < volume.real B :=
    (area_pos hr).trans_le (measureReal_mono ball hb.measure_lt_top.ne)
  have cut : b = volume.real A / volume.real B := by
    rw [show volume.real A = _ from h.area_sum incl,Finset.sum_div]
    exact (Finset.sum_filter (s:=I) (p:=fun i => x+q i ∈ B) (f:=mass E B)).symm
  have out : A ⊆ centred z ((1+t) • B) := by
    intro u hu
    obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp hu
    have a := (align i).mp (Finset.mem_filter.mp hi).2
    have c : ‖u-p i‖ ≤ t*r := by
      rw [norm_sub_rev]; exact (h.near i (incl hi) _ he).le.trans hw
    change -z+u ∈ (1+t) • B
    rw [show -z+u = -z+p i+(u-p i) by abel]
    exact outside cv ball ht a c
  have vol (k : ℝ) : volume.real (centred z (k • B)) = k^2 * volume.real B := by
    rw [← dilated,measureReal_def,centred_volume z (compact_scale hb k).measurableSet]
    rfl
  have bnd : volume (centred z ((1+t) • B)) ≠ ⊤ := by
    rw [centred_volume z (compact_scale hb _).measurableSet]
    exact (compact_scale hb _).measure_lt_top.ne
  rw [cut]
  constructor
  · rw [div_le_iff₀ pos,← vol]
    exact measureReal_mono out bnd
  · intro sub
    rw [le_div_iff₀ pos,← vol]
    refine measureReal_mono ?_ ((measure_mono out).trans_lt (lt_top_iff_ne_top.mpr bnd)).ne
    intro u hu
    change -z+u ∈ (1-t) • B at hu
    have a : u ∈ centred z B := by
      change -z+u ∈ B
      simpa only [add_zero] using inside cv ball ht lt hu
        (e:=0) (by rw [norm_zero]; positivity)
    have g := sub a
    rw [← h.partition] at g
    obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp g
    refine Set.mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,(align i).mpr ?_⟩,he⟩
    rw [show -z+p i = -z+u+(p i-u) by abel]
    exact inside cv ball ht lt hu ((h.near i hi u he).le.trans hw)

end RegularDissection.Frame.Central
