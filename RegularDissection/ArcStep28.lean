import RegularDissection.StripWalk28
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace RegularDissection.Frame.Inward

/-- Coordinates relative to the centre, in physical units. -/
def pos (X Y : ℝ) (t : ℝ × ℝ) (z : ℤ × ℤ) :=
  (t.1+((z.1:ℝ)+z.2)*X,t.2+((z.1:ℝ)-z.2)*Y)

/-- The same integer step is a permitted vertical move in the given
frame and in the frame obtained by exchanging the two coordinates. -/
def allowed (x y : ℝ) (m n : ℤ) (z : ℤ × ℤ) : Prop :=
  move28 0 y m n z.1 z.2 ∧ move28 0 x m (-n) z.1 (-z.2)

/-- With two possible steps, test just one coordinate. Ties use the
first basis vector. No choice of representatives at ties is needed later. -/
def reduce (x y : ℝ) (m n : ℤ) : ℤ × ℤ :=
  if 0 < m then
    if 0 < n ∧ y < 0 then (m,n-1)
    else if n < 0 ∧ x < 0 then (m,n+1) else (m-1,n)
  else if m < 0 then
    if n < 0 ∧ 0 < y then (m,n+1)
    else if 0 < n ∧ 0 < x then (m,n-1) else (m+1,n)
  else if 0 < n then (m,n-1) else if n < 0 then (m,n+1) else (m,n)

theorem reduce_ok (x y : ℝ) (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) :
    allowed x y m n (reduce x y m n) := by
  unfold reduce
  split_ifs <;> simp only [allowed,move28] <;> grind

def walk (X Y : ℝ) (t : ℝ × ℝ) (z : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => z
  | k+1 =>
    let u := walk X Y t z k
    let p := pos X Y t u
    reduce p.1 p.2 u.1 u.2

def steps (z : ℤ × ℤ) := z.1.natAbs + z.2.natAbs

theorem shorten {m n i j : ℤ} {y : ℝ} (h : move28 0 y m n i j) :
    steps (i,j)+1 = steps (m,n) := by
  simp only [steps]
  rcases h with h|h|h|h <;> omega

variable (X Y : ℝ) (t : ℝ × ℝ) (z : ℤ × ℤ)

theorem left (k : ℕ) (hk : k ≤ steps z) :
    steps (walk X Y t z k) + k = steps z := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    have h := ih (by omega)
    let u := walk X Y t z k
    have hn : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
      change steps u+k=steps z at h
      by_contra! hz
      rw [show steps u = 0 by simp [steps,hz.1,hz.2]] at h
      omega
    have hw := shorten (reduce_ok (pos X Y t u).1 (pos X Y t u).2 u.1 u.2 hn).1
    rw [walk]
    change steps (reduce (pos X Y t u).1 (pos X Y t u).2 u.1 u.2)+ (k+1) = steps z
    rw [Nat.add_comm k,← Nat.add_assoc]
    exact congrArg (· + k) hw |>.trans h

theorem walk_step (k : ℕ) (hk : k < steps z) :
    let u := walk X Y t z k
    let p := pos X Y t u
    allowed p.1 p.2 u.1 u.2 (walk X Y t z (k+1)) := by
  have h := left X Y t z k hk.le
  let u := walk X Y t z k
  refine reduce_ok (pos X Y t u).1 (pos X Y t u).2 u.1 u.2 ?_
  by_contra! hz
  change steps u + k = steps z at h
  rw [show steps u = 0 by simp [steps,hz.1,hz.2]] at h
  omega

theorem last : walk X Y t z (steps z) = (0,0) := by
  have h := left X Y t z (steps z) le_rfl
  have hg : steps (walk X Y t z (steps z)) = 0 := by omega
  simp [steps] at hg
  exact Prod.ext hg.1 hg.2

end RegularDissection.Frame.Inward
