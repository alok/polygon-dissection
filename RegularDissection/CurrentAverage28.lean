import RegularDissection.CurrentOrbit28

open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.IntegerPath
open Direct Central Central.Schedule
variable {G : Diagram} {m : ℕ} [NeZero m] {f : Fin m → ℂ → ℝ} {ε : ℝ}

def Stable (G : Diagram) (m : ℕ) [NeZero m] :=
  ∀ j a : Fin m, ∀ x, G.active a.val x ↔ G.active (j+a).val (G.rot j.val x)

omit [NeZero m] in
theorem nonnegative (flow : UnitFlow G m ε f) (pos : 0 < ε) (a : Fin m) (x : ℂ) :
    0 ≤ f a x ∧ (f a x=0 ↔ ¬G.active a.val x) := by
  have h := flow.1 a x
  change (if G.active a.val x then ε ≤ f a x else f a x=0) at h
  split at h
  · rename_i ok
    have p := pos.trans_le h
    exact ⟨p.le,by simp [ok,p.ne']⟩
  rename_i bad
  simp [bad,h]

theorem same_occupancy (s : Finset (Fin m)) (x : Fin m → ℂ) (j : Fin m)
    (stable : Stable G m) (flow : UnitFlow G m ε f) (pos : 0 < ε) :
    (∑ a ∈ s, f (j+a) (G.rot j.val (x a)))=0 ↔ (∑ a ∈ s, f a (x a))=0 := by
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => (nonnegative flow pos (j+i) _).1),
    sum_eq_zero_iff_of_nonneg (fun i _ => (nonnegative flow pos i _).1)]
  simp_rw [(nonnegative flow pos _ _).2,← stable j]

theorem eq_indicator {P Q : Prop} (e :
    ((if P then 1 else 0):ℝ)=0 ↔ ((if Q then 1 else 0):ℝ)=0) :
    ((if P then 1 else 0):ℝ)=(if Q then 1 else 0) := by
  by_cases p : P <;> by_cases q : Q <;> simp [p,q] at e ⊢

theorem Cycle.average (C : Cycle G m) (stable : Stable G m)
    (flow : UnitFlow G m ε f) (pos : 0 < ε) : UnitFlow G m ε (Central.symm G f) := by
  refine ⟨?_,?_,?_⟩
  · intro a x
    change if G.active a.val x then ε ≤ Central.symm G f a x else Central.symm G f a x = 0
    unfold Central.symm
    split
    · rename_i ok
      have r : (m:ℝ)⁻¹ * (∑ _j : Fin m, ε) = ε := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
          inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne m)]
      apply le_trans r.ge
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
      intro j _
      have g : G.edge (j+a).val _ _ := (stable j a x).mp ok
      have k := flow.1 (j+a) (G.rot j.val x)
      rwa [ite_eq_left g] at k
    · rename_i bad
      rw [sum_eq_zero,mul_zero]
      intro j _
      exact (nonnegative flow pos _ _).2.mpr (mt (stable j a x).mpr bad)
  · intro i x
    apply symm_rows G C.hp
    intro j
    have t := same_occupancy (labels m G.p i) (fun _ => x) j stable flow pos
    rw [rotated_row C.hp j i (fun a => f a (G.rot j.val x)),flow.2.1,flow.2.1] at t
    rw [flow.2.1]
    exact eq_indicator t
  intro i y
  apply symm_cols G C.hq C.turn
  intro j
  have t := same_occupancy (labels m G.q i) (fun a => y-ray G.z G.t a.val) j stable flow pos
  simp_rw [G.rot_sub,ray_add G C.turn] at t
  rw [rotated_row C.hq j i (fun a => f a (G.rot j.val y-ray G.z G.t a.val)),flow.2.2,flow.2.2] at t
  rw [flow.2.2]
  exact eq_indicator t

end RegularDissection.Frame.IntegerPath
