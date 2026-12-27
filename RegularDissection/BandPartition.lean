import RegularDissection.BandFloor

/-! Dissect a square into patches whose finitely many translates land
in single integer squares. An irrational horizontal projection lets us
separate these translates even after reduction modulo the grid. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {S T : Set XY}

def Placed (v : XY) (S : Set XY) : Prop :=
  ∃ i j : ℤ, ∀ p ∈ S, p + v - vec i j ∈ unit

theorem Placed.sub {v : XY} (h : Placed v S) (ht : T ⊆ S) : Placed v T := by
  obtain ⟨i,j,he⟩ := h
  exact ⟨i,j,fun p hp => he p (ht hp)⟩

theorem Cut.place (hs : Shape S) (hu : S ⊆ unit) (v : XY) : Cut (Placed v) S := by
  apply (Cut.floor hs hu (Aff.x.add (.const v.1))).refine
  rintro T ht hT ⟨i,hi⟩
  apply (Cut.floor hT (ht.trans hu) (Aff.y.add (.const v.2))).refine
  rintro U ht' hU ⟨j,hj⟩
  refine Cut.leaf hU ⟨i,j,?_⟩
  intro p hp
  have hx := Int.floor_eq_iff.mp (hi p (ht' hp))
  have hy := Int.floor_eq_iff.mp (hj p hp)
  simp only [unit,mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,vec]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

def ApartX (v : XY) (S : Set XY) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ i : ℤ, p.1 + v.1 - i ≠ q.1

theorem ApartX.sub {v : XY} (h : ApartX v S) (ht : T ⊆ S) : ApartX v T :=
  fun p hp q hq i => h p (ht hp) q (ht hq) i

theorem Cut.away (hs : Shape S) (hu : S ⊆ unit) (v : XY) (hv : ∀ i : ℤ, v.1 ≠ i) :
    Cut (ApartX v) S := by
  apply (Cut.place hs hu v).refine
  rintro T ht hT ⟨i,j,he⟩
  let r := v.1-i
  have hr : r ≠ 0 := sub_ne_zero.mpr (hv i)
  apply (Cut.floor hT (ht.trans hu) (Aff.x.scale r⁻¹)).refine
  rintro U ht' hU ⟨k,hk⟩
  apply Cut.leaf hU
  intro p hp q hq l eq
  have h₁ : 0 ≤ p.1+v.1-i ∧ p.1+v.1-i < 1 := (he p (ht' hp)).1
  have h₂ := (hu (ht (ht' hq))).1
  have e₁ : ⌊p.1+v.1⌋ = i := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have e₂ : ⌊p.1+v.1⌋ = l := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have el := e₁.symm.trans e₂
  rw [← el] at eq
  have ex : r⁻¹ * q.1 = r⁻¹ * p.1 + 1 := by
    rw [show q.1 = p.1 + r by unfold r; linarith,mul_add,inv_mul_cancel₀ hr]
  have hh := hk q hq
  rw [ex,Int.floor_add_one,hk p hp] at hh
  omega

def Scatter (m : ℕ) (v : XY) (S : Set XY) :=
  ∀ k : ℕ, k < m → Placed (k • v) S ∧ (0 < k → ApartX (k • v) S)

theorem Cut.scatter {m : ℕ} {v : XY} (hs : Shape S) (hu : S ⊆ unit)
    (hv : ∀ k : ℕ, 0 < k → k < m → ∀ i : ℤ, (k • v).1 ≠ i) :
    Cut (Scatter m v) S := by
  let P := fun (k : ℕ) (T : Set XY) => Placed (k • v) T ∧ (0 < k → ApartX (k • v) T)
  have h (k : ℕ) (T : Set XY) (ht : T ⊆ S) (hT : Shape T) :
      Cut (fun U => k < m → P k U) T := by
    apply (Cut.place hT (ht.trans hu) (k • v)).refine
    intro U ht' hU h
    by_cases he : 0 < k ∧ k < m
    · apply (Cut.away hU (ht'.trans (ht.trans hu)) _ (hv k he.1 he.2)).refine
      exact fun _ hw hW ha => Cut.leaf hW fun _ => ⟨h.sub hw,fun _ => ha⟩
    exact Cut.leaf hU fun _ => ⟨h,fun _ => by omega⟩
  have all := Cut.every (P := fun k U => k < m → P k U) (Finset.range m) h
    (fun _ _ _ ht hp hk => ⟨(hp hk).1.sub ht,fun h => ((hp hk).2 h).sub ht⟩) hs
  exact all.refine fun _ _ hT he => .leaf hT fun k hk => he k (Finset.mem_range.mpr hk) hk

end RegularDissection.Bands
