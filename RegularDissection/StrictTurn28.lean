import RegularDissection.StrictRect28

open MeasureTheory Finset Filter
noncomputable section
namespace RegularDissection.Frame.Central
open Direct
variable (G : Diagram) {m : ℕ}

def rotation (j : ℤ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun := G.rot j
  invFun := G.rot (-j)
  map_add' := G.rot_add j
  map_smul' t x := by
    change G.rot j (t • x) = t • G.rot j x
    unfold Diagram.rot
    rw [mul_smul_comm]
  left_inv x := by
    rw [← G.rot_shift,neg_add_cancel]
    simp [Diagram.rot,dir,turn]
  right_inv x := revisit G x j
  norm_map' := G.rot_norm j

theorem ray_add (ht : (m:ℝ)*G.t = 2*Real.pi) (j a : Fin m) :
    G.rot j.val (ray G.z G.t a.val) = ray G.z G.t (j+a).val := by
  rw [← G.rot_ray]
  apply Schedule.circle_period ht
  apply Int.modEq_iff_dvd.mp
  unfold Int.ModEq
  rw [Fin.val_add,Int.natCast_emod,Int.natCast_add,Int.emod_emod]

theorem AlmostContinuous.rotate (j : ℤ) {f : ℂ → ℝ} (h : AlmostContinuous f) :
    AlmostContinuous (fun x => f (G.rot j x)) := by
  let L := rotation G j
  have a : ∀ᵐ x : ℂ, ContinuousAt f (L x) :=
    L.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually h
  exact a.mono fun _ hx => hx.comp L.continuous.continuousAt

def symm (f : Fin m → ℂ → ℝ) (a : Fin m) (x : ℂ) :=
  (m:ℝ)⁻¹ * ∑ j : Fin m, f (j+a) (G.rot j.val x)

theorem symm_reg {f : Fin m → ℂ → ℝ} (h : ∀ a, AlmostContinuous (f a)) (a : Fin m) :
    AlmostContinuous (symm G f a) := by
  unfold symm
  apply (AlmostContinuous.const _).mul
  exact AlmostContinuous.sum _ (fun j _ => (h (j+a)).rotate G j.val)

theorem symm_mean [NeZero m] {f : Fin m → ℂ → ℝ} (int : ∀ a, Integrable (f a)) (a : Fin m) :
    (∫ x, symm G f a x) = (m:ℝ)⁻¹ * ∫ x, ∑ i, f i x := by
  have h (j : Fin m) : Integrable (fun x => f (j+a) (G.rot j.val x)) :=
    (rotation G j.val).measurePreserving.integrable_comp_of_integrable (int _)
  rw [show symm G f a = fun x => (m:ℝ)⁻¹ * ∑ j, f (j+a) (G.rot j.val x) from rfl,
    integral_const_mul,integral_finsetSum _ (fun j _ => h j),
    integral_finsetSum _ (fun i _ => int i)]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight a) (fun i => ∫ x, f i x))
  refine sum_congr rfl fun j _ => ?_
  let L := rotation G j.val
  exact L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding (f (j+a))

end RegularDissection.Frame.Central
