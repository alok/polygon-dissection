import RegularDissection.WideGrid

/-! Two parts of a half band consist entirely of parallel bars. A
reflection folds the selected lattice cosets onto the half box. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Grid
open Bands

variable (G : Grid) {n s N : ℕ} [NeZero n] {A : Plane} {c w : ℝ}

theorem half_box (i : Fin n) (hs : G.Swaps i)
    (ha : reflectLinear A = -A) (hu : Direction n A G.u)
    (r : ℝ) (hc : 0 < c) (hw : (N:ℝ) = c*w) (hm : s+2 ∣ N) :
    OrbitTiling n (Tri.rays n s (c⁻¹ • A)) (mark (G.half (box r w))) := by
  have he : (G.finer r hc).half (box 0 N) = G.half (box r w) := by
    ext x
    simp only [half,region,mem_ofPred_eq,box,finer,zero_add,hw,
      mul_nonneg_iff_of_pos_left hc,mul_lt_mul_iff_right₀ hc,mul_le_mul_iff_right₀ hc,
      sub_le_sub_iff_right,sub_nonneg,sub_lt_iff_lt_add,add_comm w r]
  rw [← he]
  exact (G.finer r hc).fine_box i (G.finer_swaps i hs r hc)
    (by rw [map_smul,ha,smul_neg]) (hu.scale _) hm

def diagonal (L : ℝ) : Chart where
  point z := (G.p z + G.q z - L,G.q z)
  first := (G.first.add G.second).sub (.const L)
  second := G.second

theorem diagonal_step (L : ℝ) : (G.diagonal L).step G.u = east := by
  have hp := congrArg Prod.fst G.along_step
  have hq := congrArg Prod.snd G.along_step
  simp [Chart.step,chart,east] at hp hq
  ext <;> simp [Chart.step,diagonal,east] <;> linarith

def lower (L w p q : ℝ) := 0 ≤ q ∧ q < L/2 ∧ L ≤ p+q ∧ p+q < L+w

theorem lower_rows (ha : reflectLinear A = -A) (hu : Direction n A G.u)
    (L : ℝ) (hc : 0 < c) (hw : (N:ℝ) = c*w) (hm : s+2 ∣ N) :
    OrbitTiling n (Tri.rays n s (c⁻¹ • A)) (mark (G.region (lower L w))) := by
  let F := (G.diagonal L).zoom c
  have he : east ∈ F.allowed n (c⁻¹ • A) := by
    unfold F
    rw [Chart.zoom_allowed _ n A hc]
    exact ⟨_,hu,G.diagonal_step L⟩
  have heq : F.piece (zone 0 N ∩ column (c*(L/2))) = mark (G.region (lower L w)) := by
    unfold Chart.piece
    congr 1
    ext x
    simp only [mem_preimage,mem_inter_iff,F,Chart.zoom,diagonal,zone,column,region,lower,
      mem_ofPred_eq,hw,mul_nonneg_iff_of_pos_left hc,mul_lt_mul_iff_right₀ hc,
      sub_nonneg,sub_lt_iff_lt_add,add_comm w L]
    tauto
  rw [← heq]
  exact (Paved.plain _ he hm).orbit (by rw [map_smul,ha,smul_neg])

end RegularDissection.Grid
