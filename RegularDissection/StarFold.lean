import RegularDissection.StarSelection
import RegularDissection.StarAxes
import RegularDissection.RadialFold

noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Stars
open Radial Fan Residues

variable {a : ℕ} [NeZero a] {G : Grid} {m : ℤ}

theorem phase_off (G : Grid) (hm : m ≠ 0) (v : ℝ) (hv : v ∈ Ico (0:ℝ) 1) :
    ∀ᶠ x in residual Plane, phase G m x ≠ v := by
  have ht := ((G.first.sub G.second).scale m).different_fract (Coordinate.const v)
    (by
      refine ⟨0,0-G.u,?_⟩
      rw [(G.along _).1,(G.along _).2]
      have h₀ : (m:ℝ) ≠ 0 := by exact_mod_cast hm
      intro he
      apply h₀
      linarith)
  rwa [Int.fract_eq_self.mpr hv] at ht

theorem reflected_selection {n : ℕ} (hm : m ≠ 0) (H : Grid) (i : Fin n)
    (sw : H.Swaps i) (R : ℝ → ℝ → Prop) (sym : ∀ x y, R x y ↔ R y x) :
    select H m R + reflect (turn i (select H m R)) =ᶠ[residual Plane] mark (H.region R) := by
  filter_upwards [phase_off H hm 0 (by constructor <;> norm_num),
    phase_off H hm (1/2) (by constructor <;> norm_num)] with x h₀ h₁
  let y := spin i (reflectIsometry x)
  have hr : phase H m y = 1-phase H m x := by
    unfold phase y
    rw [(sw x).1,(sw x).2,show (m:ℝ)*(H.q x-H.p x) = -(m*(H.p x-H.q x)) by ring]
    exact Int.fract_neg h₀
  have hs : R (H.p y) (H.q y) ↔ R (H.p x) (H.q x) := by
    unfold y
    rw [(sw x).1,(sw x).2]
    exact sym _ _
  change select H m R x + select H m R y = bit (R (H.p x) (H.q x))
  rw [select_apply,select_apply,hr,hs]
  rcases lt_or_gt_of_ne h₁ with h|h
  · rw [ite_eq_left h,ite_eq_right (by linarith : ¬1-phase H m x < 1/2),add_zero]
  rw [ite_eq_right h.not_gt,ite_eq_left (by linarith : 1-phase H m x < 1/2),zero_add]

theorem fold_seed (hn : 3 ≤ a*3) (hm : m ≠ 0)
    (h : tile a (axesGrid hn) (spread (axesGrid hn) (seed (axesGrid hn) m 0 (1/2)))) :
    tile a (axesGrid hn) (mark (Fan.half (a*3))) := by
  rw [spread_seed] at h
  unfold tile at *
  apply h.fold 0 0
  have hr : ∀ x y, Radial.triangle 16 x y ↔ Radial.triangle 16 y x := by
    intro x y
    unfold Radial.triangle
    rw [add_comm x y]
    exact and_left_comm
  refine (reflected_selection hm (axesGrid hn) 0 (fan_swap hn _) _ hr).trans
    ((fan_region hn (by norm_num : (0:ℝ) < 16)).trans ?_)
  have he : mark (Fan.half (a*3)) + reflect (turn (0 : Fin (a*3)) (mark (Fan.half (a*3)))) =
      total mirror (mark (Fan.half (a*3))) := by
    funext x
    rw [total,Fintype.sum_bool,add_comm,Pi.add_apply,reflect,turn,spin_zero]
    have hf : (mirror true).symm x = reflectIsometry x :=
      (mirror true).symm_apply_eq.mpr (reflectIsometry_involutive x).symm
    rw [hf]
    rfl
  rw [he]
  exact (bisect hn).count.symm

theorem hex (hn : 3 ≤ a*3) (ha : Even a) (hs : a*3 = 6)
    (tables : ∀ b, certified false (single b)) :
    tile a (axesGrid hn) (mark (Fan.half (a*3))) := by
  let H := axes ha hn false (fun _ => by rw [hs,six_gap])
  let F := axesGrid hn
  have h (b : Bool) (p : Weight) (hp : HasRule p) : tile a F (row F p b) := by
    have hh := H.table hp (tables b)
    simpa only [single,target,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      first_level] using hh
  have hc := OrbitTiling.add (h true _ (rules F).1) (h false _ (rules F).2)
  have ht : tile a F (F.selected (Radial.triangle 16)) := by
    rw [show (16:ℝ) = (↑(15:ℕ):ℝ)+1 by norm_num,Radial.triangle_array]
    exact hc
  exact Radial.fold hn (by norm_num : (0:ℝ) < 16) ht

end RegularDissection.Stars
