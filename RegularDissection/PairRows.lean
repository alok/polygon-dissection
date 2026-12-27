import RegularDissection.Rows
import RegularDissection.Divisors

/-! Opposite rows are translated in reverse order. Pairing them leaves a
single rotation and translation acting on the union of the two strips. -/

noncomputable section
open Set Pentagon

namespace RegularDissection
variable {a t : ℕ}

namespace PairRows

def front (i : Fin a) : Fin (2*a) := ⟨i.val, by omega⟩

def index (ha : 2 ≤ a) (v : (Fin a × Fin t) × Bool) : Fin (2*a) × Fin t :=
  if v.2 then (front v.1.1 + opposite ha, Fin.rev v.1.2) else (front v.1.1, v.1.2)

theorem bijective (ha : 2 ≤ a) : Function.Bijective (index (t := t) ha) := by
  have hv (i : Fin a) : (front i + opposite ha).val = i.val + a := by
    rw [Fin.val_add]
    exact Nat.mod_eq_of_lt (by change i.val + a < 2*a; omega)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp; ring⟩
  rintro ⟨⟨i,j⟩,b⟩ ⟨⟨k,l⟩,c⟩ h
  have e := congrArg (fun u => u.1.val) h
  have d := congrArg Prod.snd h
  have hfront (u : Fin a) : (front u).val = u.val := rfl
  cases b <;> cases c <;>
    simp only [index, Bool.false_eq_true, ↓reduceIte, hv, hfront] at e d
  · rw [Fin.ext (show i.val = k.val by omega), d]
  · omega
  · omega
  · rw [Fin.ext (show i.val = k.val by omega), Fin.rev_injective d]

def inner (t : ℕ) (u : Plane) (b : Bool) : Plane ≃ᵢ Plane :=
  if b then (LinearIsometryEquiv.neg ℝ).toIsometryEquiv.trans
    (IsometryEquiv.constVAdd (-(((t-1 : ℕ) : ℝ) • u)))
  else IsometryEquiv.refl Plane

def outer (u : Plane) (v : Fin a × Fin t) : Plane ≃ᵢ Plane :=
  (translate u v.2).trans (spin (front v.1)).toIsometryEquiv

theorem paired (ha : 2 ≤ a) (u : Plane) (v : (Fin a × Fin t) × Bool) :
    (inner t u v.2).trans (outer u v.1) = row u (index ha v) := by
  let _ : NeZero (2*a) := ⟨by omega⟩
  rcases v with ⟨⟨i,j⟩,b⟩
  ext x : 1
  cases b
  · rfl
  have hv : ((Fin.rev j).val : ℝ) + j.val = ↑(t-1 : ℕ) := by
    exact_mod_cast (show (Fin.rev j).val + j.val = t-1 by rw [Fin.val_rev]; omega)
  change spin (front i) ((j.val : ℝ) • u + (-(((t-1 : ℕ) : ℝ) • u) + -x)) =
    spin (front i + opposite ha) (((Fin.rev j).val : ℝ) • u + x)
  rw [spin_add, spin_opposite, ← hv, add_smul]
  congr 1
  abel

theorem group {P T : Set Plane} {u : Plane} (ha : 2 ≤ a)
    (h : Dissects T P (@row (2*a) t u)) :
    Dissects T (⋃ b, inner t u b '' P) (@outer a t u) := by
  let e := Equiv.ofBijective _ (bijective (t := t) ha)
  apply Dissects.group
  convert h.reindex e using 1
  exact funext (paired ha u)

end PairRows

theorem even_parts (ha : 2 ≤ a) (ht : 0 < t) : CanDissect (2*a) (a*t) := by
  obtain ⟨P, h⟩ := Radii.rows ha ht
  exact from_frame (PairRows.group ha h) (by simp)

end RegularDissection
