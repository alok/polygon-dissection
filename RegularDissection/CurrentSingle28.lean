import RegularDissection.CurrentWeight28

open OddFour (Rule Flat)
open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.IntegerPath
open Central.Schedule Direct
variable {G : Diagram} {m : ℕ}

structure Cycle (G : Diagram) (m : ℕ) : Prop where
  pos : 0 < m
  hp : G.p ∣ m
  hq : G.q ∣ m
  turn : (m:ℝ)*G.t=2*Real.pi
  period : ∀ i j, (m:ℤ) ∣ j-i → G.B j=G.B i

theorem stamp_change {p : ℕ} {i j : ℤ} (d : (p:ℤ) ∣ j-i) (U : ℂ → Prop) (t : ℂ) :
    stamp p U j t = stamp p U i t := by
  funext k x
  have r : (p:ℤ) ∣ j-k ↔ (p:ℤ) ∣ i-k := by
    constructor
    · intro e
      simpa using dvd_sub e d
    intro e
    rw [show j-k=j-i+(i-k) by abel]
    exact dvd_add d e
  simp only [stamp,r]

theorem one_label (a : Fin m) (p : ℕ) (i : ℤ) (f : ℂ → ℤ) (v : Fin m → ℂ) :
    (∑ b ∈ labels m p i, (if b=a then f else 0) (v b)) =
      if (p:ℤ) ∣ a.val-i then f (v a) else 0 := by
  rw [labels,sum_filter,sum_eq_single a]
  · simp
  · intro b _ h
    simp [h]
  simp

theorem unit_edge (G : Diagram) (a : Fin m) {U : ℂ → Prop} (reg : Rule U) (t : ℂ)
    (ok : ∀ x, U x → G.active a.val (x+t)) :
    Has G m (stamp G.p U a.val t) (stamp G.q U a.val (t+ray G.z G.t a.val)) := by
  let f := fun x => mark U (x-t)
  refine ⟨fun b => if b=a then f else 0,?_,?_,?_,?_⟩
  · intro b
    change Simple (if b=a then f else 0)
    split
    · exact .atom (reg.comp (Flat.id.sub (Flat.const t)))
    exact .zero
  · intro b x nz
    change (if b=a then f else 0) x ≠ 0 at nz
    split at nz
    · rename_i h
      subst b
      have u : U (x-t) := by
        by_contra no
        simp [f,mark,no] at nz
      simpa only [sub_add_cancel] using ok (x-t) u
    exact (nz rfl).elim
  · intro i x
    exact one_label a G.p i f (fun _ => x)
  intro i y
  rw [one_label a G.q i f (fun b => y-ray G.z G.t b.val)]
  unfold f stamp
  rw [show y-ray G.z G.t a.val-t=y-(t+ray G.z G.t a.val) by abel]

theorem Cycle.edge (C : Cycle G m) (i : ℤ) {U : ℂ → Prop} (reg : Rule U) (t : ℂ)
    (ok : ∀ x, U x → G.active i (x+t)) :
    Has G m (stamp G.p U i t) (stamp G.q U i (t+ray G.z G.t i)) := by
  have hm := C.pos
  have pm : (0:ℤ) < m := by omega
  have pos := Int.emod_nonneg i pm.ne'
  have lt := Int.emod_lt_of_pos i pm
  let a : Fin m := ⟨(i % (m:ℤ)).toNat,by omega⟩
  have rem : (a.val:ℤ)=i % (m:ℤ) := Int.toNat_of_nonneg pos
  have d : (m:ℤ) ∣ i-a.val := by
    apply Int.modEq_iff_dvd.mp
    unfold Int.ModEq
    rw [rem,Int.emod_emod]
  have hp := dvd_trans (by exact_mod_cast C.hp : (G.p:ℤ) ∣ m) d
  have hq := dvd_trans (by exact_mod_cast C.hq : (G.q:ℤ) ∣ m) d
  have v := circle_period (G:=G) C.turn _ _ d
  rw [stamp_change hp,stamp_change hq,v]
  apply unit_edge G a reg t
  intro x hx
  have h := ok x hx
  unfold Diagram.active Diagram.edge Legal at h ⊢
  rwa [G.period _ _ hp,C.period _ _ d,v] at h

end RegularDissection.Frame.IntegerPath
