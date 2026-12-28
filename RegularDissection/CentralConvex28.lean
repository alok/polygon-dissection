import RegularDissection.CentralArea28
import Mathlib.Analysis.Convex.Basic

open MeasureTheory Metric
open scoped Pointwise Classical
noncomputable section
namespace RegularDissection.Frame.Central
variable {B : Set ℂ} {r t : ℝ}

/-- A body with an interior disk has uniform inner and outer parallel
    estimates regardless of the number of sides. -/
theorem factor (ball : closedBall 0 r ⊆ B) (ht : 0 < t)
    {e : ℂ} (he : ‖e‖ ≤ t*r) : ∃ v ∈ B, t • v = e := by
  refine ⟨t⁻¹ • e,ball ?_,smul_inv_smul₀ ht.ne' _⟩
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  exact (inv_mul_le_iff₀ ht).mpr he

theorem inside (conv : Convex ℝ B) (ball : closedBall 0 r ⊆ B)
    (ht : 0 < t) (lt : t ≤ 1)
    {x e : ℂ} (hx : x ∈ (1-t) • B) (he : ‖e‖ ≤ t*r) : x+e ∈ B := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := factor ball ht he
  exact conv hu hv (sub_nonneg.mpr lt) ht.le (by ring)

theorem outside (conv : Convex ℝ B) (ball : closedBall 0 r ⊆ B)
    (ht : 0 < t) {x e : ℂ} (hx : x ∈ B) (he : ‖e‖ ≤ t*r) :
    x+e ∈ (1+t) • B := by
  obtain ⟨v,hv,rfl⟩ := factor ball ht he
  have a := conv hx hv (a:=1/(1+t)) (b:=t/(1+t)) (by positivity) (by positivity)
    (by rw [← add_div,div_self (by positivity)])
  refine ⟨_,a,?_⟩
  have k : 1+t ≠ 0 := by positivity
  dsimp only
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ k,mul_div_cancel₀ _ k,one_smul]

theorem twice (conv : Convex ℝ B) {x y : ℂ} (hx : x ∈ B) (hy : y ∈ B) :
    x + y ∈ (2:ℝ) • B := by
  have a := conv hx hy (a:=(1:ℝ)/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨_,a,?_⟩
  dsimp only
  rw [smul_add,smul_smul,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul,one_smul]

theorem dilated (B : Set ℂ) (t : ℝ) :
    volume.real (t • B) = t^2*volume.real B := by
  simp only [measureReal_def,Measure.addHaar_smul,Complex.finrank_real_complex,
    abs_of_nonneg (sq_nonneg t),ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg t)]

def centred (z : ℂ) (B : Set ℂ) := (fun p => -z+p) ⁻¹' B

theorem centred_volume (z : ℂ) (hB : MeasurableSet B) :
    volume (centred z B) = volume B :=
  (measurePreserving_add_left volume (-z)).measure_preimage hB.nullMeasurableSet

end RegularDissection.Frame.Central
