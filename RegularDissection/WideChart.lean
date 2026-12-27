import RegularDissection.WideRay

/-! Pull an oblique paving back by affine coordinates on the plane.
An allowed step is the increment of a rotated or reversed copy of A. -/
noncomputable section
open Set Pentagon
namespace RegularDissection

theorem Coordinate.formula {p : Plane → ℝ} (h : Coordinate p) :
    ∃ a b c : ℝ, ∀ x : Plane, p x = a*x 0 + b*x 1 + c := by
  obtain ⟨a,b,c,he⟩ := h
  refine ⟨a,b,c,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := complexToPlane.surjective x
  exact he z

namespace Bands

structure Chart where
  point : Plane → XY
  first : Coordinate (fun z => (point z).1)
  second : Coordinate (fun z => (point z).2)

instance : CoeFun Chart (fun _ => Plane → XY) := ⟨Chart.point⟩

namespace Chart
variable (F : Chart) {n : ℕ} {A u : Plane}

def step (u : Plane) := F u - F 0
def allowed (n : ℕ) (A : Plane) := {d : XY | ∃ u, Direction n A u ∧ F.step u = d}
def piece (S : Set XY) := mark (F ⁻¹' S)

theorem rule {S : Set XY} (h : Shape S) : HasRule (F.piece S) :=
  HasRule.mark (h _ _ F.first F.second)

theorem formula : ∃ a b c d : ℝ, ∀ x : Plane,
    F.step x = (a*x 0 + b*x 1,c*x 0 + d*x 1) := by
  obtain ⟨a,b,e,he⟩ := F.first.formula
  obtain ⟨c,d,g,hg⟩ := F.second.formula
  refine ⟨a,b,c,d,fun x => ?_⟩
  ext <;> simp only [step,Prod.fst_sub,Prod.snd_sub,he,hg] <;> simp

theorem step_add (u v : Plane) : F.step (u+v) = F.step u + F.step v := by
  obtain ⟨_,_,_,_,h⟩ := F.formula
  ext <;> simp only [h,Prod.fst_add,Prod.snd_add,plane_add_apply] <;> ring

theorem step_smul (c : ℝ) (u : Plane) : F.step (c • u) = c • F.step u := by
  obtain ⟨_,_,_,_,h⟩ := F.formula
  ext <;> simp only [h,Prod.smul_fst,Prod.smul_snd,plane_smul_apply,smul_eq_mul] <;> ring

theorem step_neg (u : Plane) : F.step (-u) = -F.step u := by
  simpa using F.step_smul (-1) u

theorem step_sub (u v : Plane) : F.step (u-v) = F.step u - F.step v := by
  rw [sub_eq_add_neg,F.step_add,F.step_neg,sub_eq_add_neg]

theorem sub (x u : Plane) : F (x-u) = F x - F.step u := by
  have he := F.step_sub x u
  unfold step at he ⊢
  exact sub_left_inj.mp (show F (x-u)-F 0 = (F x - (F u - F 0))-F 0 by rw [he]; abel)

theorem sub_nsmul (x u : Plane) (j : ℕ) :
    F (x - (j:ℝ) • u) = F x - j • F.step u := by
  rw [F.sub,F.step_smul,Nat.cast_smul_eq_nsmul]

theorem mem_allowed (h : Direction n A u) : F.step u ∈ F.allowed n A := ⟨u,h,rfl⟩

end Chart
end Bands
end RegularDissection
