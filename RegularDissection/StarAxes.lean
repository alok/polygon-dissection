import RegularDissection.StarAngle
import RegularDissection.StarRoute

noncomputable section
open Pentagon Real
namespace RegularDissection.Stars
open Radial Residues
variable {n a : ℕ} [NeZero n] [NeZero a]

theorem negative_turn (hn : 3 ≤ n) (x : Plane) :
    spin (-1 : Fin n) x = (2-gap n) • x - spin (1 : Fin n) x := by
  have he : (1 : Fin n).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have h : spin (-1 : Fin n) x = linearRotate (-(2*π/n)) x := by
    apply (spin (1 : Fin n)).injective
    rw [spin_spin_neg,spin,he,Nat.cast_one,mul_one,linearRotate_add,add_neg_cancel]
    apply Pentagon.Plane.ext <;> simp
  rw [h,spin,he,Nat.cast_one,mul_one]
  apply Pentagon.Plane.ext <;> simp [gap] <;> ring

def axesGrid (hn : 3 ≤ n) := fanGrid hn 16 (by norm_num)

theorem axes (ha : Even a) (hn : 3 ≤ a*3) (b : Bool)
    (hb : b = false → gap (a*3) = 1) :
    Axes a (axesGrid hn) (gap (a*3)) b := by
  let G := axesGrid hn
  have hv : spin (1 : Fin (a*3)) G.u = G.v := by
    change spin _ ((16:ℝ)⁻¹ • Fan.lower _) = (16:ℝ)⁻¹ • Fan.upper _
    rw [map_smul,common_step hn]
  have he : reflectLinear G.u = G.v := by
    change reflectLinear ((16:ℝ)⁻¹ • Fan.lower _) = (16:ℝ)⁻¹ • Fan.upper _
    rw [map_smul,upper_lower]
  refine ⟨ha,⟨0,map_zero _,spin_zero _⟩,⟨1,Blocks.layer_one,hv⟩,
    ⟨1,Blocks.layer_one,hv.trans he.symm⟩,⟨-1,?_,?_⟩,hb⟩
  · rw [map_neg,Blocks.layer_one]
    decide
  · rw [negative_turn hn,hv]

end RegularDissection.Stars
