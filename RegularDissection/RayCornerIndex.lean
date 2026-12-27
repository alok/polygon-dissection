import RegularDissection.LatticeTriangle

/-! The top part of the corner is a square minus one point. The indices
of the two families of starting points give the product coordinates
of every remaining point. -/
namespace RegularDissection.Tri
open Set

def cap (s : ℕ) : Set Point :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ s ∧ 1 ≤ p.2 ∧ p.2 ≤ s+1 ∧ (p.1 < s ∨ p.2 < s+1)}

def rootL {s : ℕ} (j : Fin s) : Point := (s,(s:ℤ)-j)
def rootU {s : ℕ} (i : Fin s) : Point := ((s:ℤ)-1-i,s+1)
def middle {s : ℕ} (i j : Fin s) : Point := ((s:ℤ)-1-i,(s:ℤ)-j)

def capPoint (s : ℕ) : Fin s ⊕ (Fin s ⊕ (Fin s × Fin s)) → Point
  | .inl j => rootL j
  | .inr (.inl i) => rootU i
  | .inr (.inr (i,j)) => middle i j

theorem cap_inj (s : ℕ) : Function.Injective (capPoint s) := by
  rintro (i|j|⟨i,j⟩) (k|l|⟨k,l⟩) <;> simp [capPoint,rootL,rootU,middle] <;> omega

theorem cap_range (s : ℕ) : range (capPoint s) = cap s := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨(i|j|⟨i,j⟩),he⟩ <;> simp [capPoint,rootL,rootU,middle] at he <;>
      simp only [cap,mem_ofPred_eq] <;> omega
  simp only [cap,mem_ofPred_eq]
  intro h
  by_cases hx : x = s
  · exact ⟨.inl ⟨((s:ℤ)-y).toNat,by omega⟩,by simp [capPoint,rootL]; omega⟩
  let i : Fin s := ⟨((s:ℤ)-1-x).toNat,by omega⟩
  by_cases hy : y = s+1
  · exact ⟨.inr (.inl i),by simp [capPoint,rootU,i]; omega⟩
  exact ⟨.inr (.inr (i,⟨((s:ℤ)-y).toNat,by omega⟩)),by simp [capPoint,middle,i]; omega⟩

theorem decompose_corner (s : ℕ) :
    corner (s+2) = panel (s+2) 0 (fun _ => 1) ∪ cap s ∧
      Disjoint (panel (s+2) 0 (fun _ => 1)) (cap s) := by
  constructor
  · ext ⟨x,y⟩
    simp only [mem_union,corner,cap,panel,Col,Pi.zero_apply,mem_ofPred_eq,top]
    split_ifs <;> omega
  exact disjoint_left.mpr fun _ hp hq => (not_lt.mpr hq.2.2.1) hp.2.2

end RegularDissection.Tri
