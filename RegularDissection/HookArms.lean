import RegularDissection.HookCopy

/-! One translated hook on either of the two rows of a width-three
layer. All equalities are on integer indices of open unit triangles. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Hex
open Move
variable {k : ℕ} {u : Code → ℕ}

def cyc (c : Code) : Code := (c.2.1,c.2.2,c.1)

theorem Copies.translate (h : Copies k u) (a b : ℤ) :
    Copies k (fun c => u (drag (-a) (-b) c)) := by
  apply h.post (T a b)
  · intro c z
    simp only [Move.index,drag,Prod.ext_iff]
    omega
  intro c hc
  apply decide_eq_true; have hh := of_decide_eq_true hc; simp only [drag]
  omega

theorem Copies.rotate (h : Copies k u) : Copies k (fun c => u (cyc c)) := by
  apply h.post (seq R R)
  · intro c z
    simp only [Move.index,Function.comp_apply,cyc,step,Prod.ext_iff]
    omega
  intro c hc
  apply decide_eq_true; have hh := of_decide_eq_true hc; simp only [cyc]
  omega

def firstArm (s i : ℕ) (c : Code) :=
  bit (((s:ℤ) ≤ c.2.1 ∧ c.2.1 < s+2) ∧ (i:ℤ) = -c.2.2) +
  bit (c.2.1 = (s:ℤ)+2 ∧ (i:ℤ) = c.1+s+3)

def secondArm (s i : ℕ) (c : Code) :=
  bit ((-(s:ℤ)-3 ≤ c.2.2 ∧ c.2.2 < -(s:ℤ)-1) ∧ (i:ℤ) = (s:ℤ)+2-c.2.1) +
  bit (c.2.2 = -(s:ℤ)-1 ∧ (i:ℤ) = c.1+2)

theorem one_first (s i : ℕ) : Copies 1 (firstArm s i) := by
  have h : Copies 1 (fun c => bit (small (flip c))) := by
    apply Copies.single.post S flip
    · intro c z
      simp only [Move.index,flip,Prod.ext_iff]
      omega
    intro c hc
    apply decide_eq_true; have hh := of_decide_eq_true hc; simp only [flip]
    omega
  convert h.translate (-(s:ℤ)-3+i) (s+2) using 1
  funext c
  unfold firstArm
  symm
  apply split_bit
  · simp only [small,flip,drag]; omega
  omega

theorem one_second (s i : ℕ) : Copies 1 (secondArm s i) := by
  have h : Copies 1 (fun c => bit (small (step c))) := by
    apply Copies.single.post (repeatTurn 5) step
    · intro c z
      simp only [repeatTurn,Move.index,Function.comp_apply,step,drag,Prod.ext_iff]
      omega
    intro c hc
    apply decide_eq_true; have hh := of_decide_eq_true hc; simp only [step]
    omega
  convert h.translate (-2+(i:ℤ)) ((s:ℤ)+3-i) using 1
  funext c
  unfold secondArm
  symm
  apply split_bit
  · simp only [small,step,drag]; omega
  omega

end RegularDissection.Hex
