import RegularDissection.RadialFan
import RegularDissection.RadialRoute

noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Radial
open Fan Residues
variable {n a : ℕ} [NeZero n] [NeZero a] {ι : Type*} [Fintype ι]

theorem fold (hn : 3 ≤ n) {m : ℝ} (hm : 0 < m)
    {g : ι → Unified.Motion}
    (h : OrbitTiling n g ((fanGrid hn m hm).selected (triangle m))) :
    OrbitTiling n g (mark (Fan.half n)) := by
  apply h.fold 0 0
  have hr : ∀ p q, triangle m p q ↔ triangle m q p := by
    intro p q
    unfold triangle
    rw [add_comm p q]
    tauto
  refine ((fanGrid hn m hm).unfold_selected _ 0 hr (fan_swap hn hm)).trans
    ((fan_region hn hm).trans ?_)
  have he : mark (Fan.half n) + reflect (turn (0 : Fin n) (mark (Fan.half n))) =
      total mirror (mark (Fan.half n)) := by
    funext x
    rw [total,Fintype.sum_bool,add_comm,Pi.add_apply,reflect,turn,spin_zero]
    have hf : (mirror true).symm x = reflectIsometry x :=
      (mirror true).symm_apply_eq.mpr (reflectIsometry_involutive x).symm
    rw [hf]
    rfl
  rw [he]
  exact (bisect hn).count.symm

theorem tables (ha : Even a) (hn : 3 ≤ a*3) {m : ℕ} {s t : List Walk}
    (hs : covers s m = true) (ht : covers t (m+1) = true) :
    ∃ A : Plane, OrbitTiling (a*3) (motions a (cyclic (a*3)) (fun _ : Unit => A))
      (mark (Fan.half (a*3))) := by
  let N := (m : ℝ)+1
  have hN : 0 < N := by unfold N; positivity
  let G := fanGrid hn N hN
  let A := G.u
  have h₀ : direction a A (0 : Fin 3) G.u := ⟨0,map_zero _,spin_zero _⟩
  have h₁ : direction a A (1 : Fin 3) G.v := by
    refine ⟨1,Blocks.layer_one,?_⟩
    change spin _ (N⁻¹ • Fan.lower _) = N⁻¹ • Fan.upper _
    rw [map_smul,common_step hn]
  have he : reflectLinear A = G.v := by
    change reflectLinear (N⁻¹ • Fan.lower _) = N⁻¹ • Fan.upper _
    rw [map_smul,upper_lower]
  have hd : direction a A (1 : Fin 3) (reflectLinear A) := he.symm ▸ h₁
  have hv : direction a A ((0 : Fin 3)+1) G.v := by simpa using h₁
  have hg := (table_tile ha hd one_ne_zero h₀ hv (rules G).1 ht).add
    (table_tile ha hd one_ne_zero h₀ hv (rules G).2 hs)
  refine ⟨A,fold hn hN ?_⟩
  rwa [← triangle_array] at hg

end RegularDissection.Radial
