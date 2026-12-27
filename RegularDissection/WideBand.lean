import RegularDissection.WideBox

/-! Split a half band exactly into parallel rows, half a box, and one
translated triangle. These three parts use the very same motions. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Grid
open Bands
variable (G : Grid) {n : ℕ} [NeZero n] {A : Plane} {d L : ℝ}

def corner (L : ℝ) := G.chart.move (L/2+3/2) (L/2)

theorem cut_half (hL : 0 ≤ L) :
    mark (G.region (lower L 3)) + mark (G.half (box (L/2) (3/2))) +
      (G.corner L).piece (triangle (3/2)) = mark (G.half (band L)) := by
  funext z
  change bit (lower L 3 (G.p z) (G.q z)) +
    bit (box (L/2) (3/2) (G.p z) (G.q z) ∧ G.q z ≤ G.p z) +
    bit ((G.p z-(L/2+3/2),G.q z-L/2) ∈ triangle (3/2)) =
    bit (band L (G.p z) (G.q z) ∧ G.q z ≤ G.p z)
  simp only [lower,box,triangle,mem_ofPred_eq,band,bit]
  split_ifs <;> grind

theorem corner_axes (hu : Direction n A G.u) (hv : Direction n A G.v)
    (hd : 0 < d) (he : G.u-G.v = d • A) (L : ℝ) :
    Axes n A (G.corner L) d := by
  have hp : G.chart.step A = (d⁻¹,-d⁻¹) := by
    have hh := G.chart.step_sub G.u G.v
    rw [he,Chart.step_smul,G.along_step,G.across_step] at hh
    calc
      G.chart.step A = d⁻¹ • (d • G.chart.step A) := by
        rw [smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
      _ = _ := by rw [hh]; ext <;> simp [east,north]
  refine ⟨hd,?_,?_,?_⟩ <;> rw [corner,Chart.move_allowed]
  · exact ⟨_,hu,G.along_step⟩
  · exact ⟨_,hv,G.across_step⟩
  exact ⟨A,⟨0,.inl (by simp)⟩,hp⟩

theorem common_half (hn : 5 ≤ n) (hne : n ≠ 6) (ha : reflectLinear A = -A)
    (i : Fin n) (hs : G.Swaps i) (hu : Direction n A G.u) (hv : Direction n A G.v)
    (hd : 0 < d) (he : G.u-G.v = d • A) (hL : 0 ≤ L) (s : ℕ) :
    ∃ b : ℕ, 0 < b ∧ (s+2 ∣ b) ∧ ∀ H : ℕ, 0 < H → b ∣ H →
      OrbitTiling n (Tri.rays n s ((2*H:ℝ)⁻¹ • A)) (mark (G.half (band L))) := by
  obtain ⟨b,hb,hm,ht⟩ := (G.corner_axes hu hv hd he L).triangle_scale hn hne ha s
  refine ⟨b,hb,hm,fun H hp hH => ?_⟩
  have hc : 0 < (2*H:ℝ) := by positivity
  have hu₁ := G.lower_rows ha hu L hc (show ((6*H:ℕ):ℝ) = 2*H*3 by push_cast; ring)
    (dvd_mul_of_dvd_right (hm.trans hH) 6)
  have hu₂ := G.half_box i hs ha hu (L/2) hc
    (show ((3*H:ℕ):ℝ) = 2*H*(3/2) by push_cast; ring) (dvd_mul_of_dvd_right (hm.trans hH) 3)
  have hu₃ := ht H hp hH (2*H) hc
  rw [zoom_triangle _ hp] at hu₃
  rw [← G.cut_half hL]
  exact (hu₁.add hu₂).add hu₃

end RegularDissection.Grid
