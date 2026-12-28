import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

namespace RegularDissection.Frame.Phase28
/- Narrow extraction from RingRAngle and RingRDecode. -/
def index (a H : ℕ) (last : Bool) := if last then a-H else H

def separated (a g H G : ℕ) :=
  H < G+g ∧ G < H+g ∧ g < H+G ∧ g+2*max H G < a ∧ 0<H ∧ 0<G

def liftIndex (M H : ℕ) (t : Bool) := if t then M-H else M+H

theorem lift_mod {a M H : ℕ} (ha : M<a) (h : H ≤ M) (t : Bool) :
    M+index a H t ≡ liftIndex M H t [MOD a] := by
  cases t
  · exact Nat.ModEq.refl _
  · change M+(a-H) ≡ M-H [MOD a]
    rw [show M+(a-H)=M-H+a by omega,Nat.ModEq,Nat.add_mod_right]

theorem cancel_offset {a c g H G : ℕ} {t t' : Bool} {u v : ℕ}
    (hd : separated a g H G) (hu : u=0 ∨ u=g) (hv : v=0 ∨ v=g)
    (he : c+u+index a H t ≡ c+v+index a G t' [MOD a]) :
    u=v ∧ H=G ∧ t=t' := by
  let M := max H G
  have hH : H ≤ M := le_max_left _ _
  have hG : G ≤ M := le_max_right _ _
  unfold separated at hd
  change _ ∧ _ ∧ _ ∧ g+2*M<a ∧ _ at hd
  have hm : M<a := by omega
  rw [add_assoc,add_assoc] at he
  have hx := (Nat.ModEq.add_left_cancel' c he).add_left M
  rw [show M+(u+index a H t)=u+(M+index a H t) by omega,
      show M+(v+index a G t')=v+(M+index a G t') by omega] at hx
  have ht := (((lift_mod hm hH t).add_left u).symm.trans hx).trans ((lift_mod hm hG t').add_left v)
  have hb (n i : ℕ) (b : Bool) (hn : n=0 ∨ n=g) (h : i ≤ M) : n+liftIndex M i b < a := by
    unfold liftIndex;split <;> omega
  rw [Nat.ModEq,Nat.mod_eq_of_lt (hb _ _ _ hu hH),Nat.mod_eq_of_lt (hb _ _ _ hv hG)] at ht
  cases t <;> cases t' <;> simp only [liftIndex,ite_true,Bool.false_eq_true,ite_false] at ht <;> simp <;> omega

def number (j a q c g H : ℕ) (axis last : Bool) :=
  j + q*(c + (if axis then g else 0) + index a H last)

/-- Once the block is known the two short disjoint intervals
    and their negatives recover all four choices. -/
theorem read_number {a q j c g H G : ℕ} {b b' t t' : Bool}
    (hq : 0 < q) (hd : separated a g H G)
    (hn : number j a q c g H b t ≡ number j a q c g G b' t' [MOD q*a]) :
    H = G ∧ b = b' ∧ t = t' := by
  unfold number at hn
  have h := Nat.ModEq.add_left_cancel' j hn
  rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h
  have he := Nat.eq_of_mul_eq_mul_left hq h
  obtain ⟨h₁,h₂,h₃⟩ := cancel_offset (c:=c) (t:=t) (t':=t')
    (u:=if b then g else 0) (v:=if b' then g else 0)
    hd (by split <;> simp) (by split <;> simp) he
  refine ⟨h₂,?_,h₃⟩
  unfold separated at hd
  cases b <;> cases b' <;> simp at h₁ ⊢ <;> omega

theorem layer {j a q c g H : ℕ} {b t : Bool} :
    number j a q c g H b t ≡ j [MOD q] := by
  unfold number
  rw [Nat.ModEq, Nat.add_mul_mod_self_left]

end RegularDissection.Frame.Phase28
