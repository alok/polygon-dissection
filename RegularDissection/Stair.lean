import RegularDissection.WordPower

/-! A descending block of fixed length is equivalent to the empty word. -/
noncomputable section
namespace RegularDissection.Tri

def stair (h : ℤ) : ℕ → Word
  | 0 => []
  | n+1 => h :: stair (h-1) n

@[simp] theorem stair_length (h : ℤ) (k : ℕ) : (stair h k).length = k := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih => simp [stair,ih]

theorem stair_add (h : ℤ) (j k : ℕ) :
    stair h (j+k) = stair h j ++ stair (h-j) k := by
  induction j generalizing h with
  | zero => simp [stair]
  | succ j ih =>
    rw [Nat.succ_add,stair,stair,ih,List.cons_append]
    rw [show h-1-j = h-((j+1:ℕ):ℤ) by omega]

namespace Columns
variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem stair_residue {h k : ℤ} (he : h ≡ k [ZMOD m]) (s : ℕ) :
    read m (stair h s) = read m (stair k s) := by
  induction s generalizing h k with
  | zero => rfl
  | succ s ih =>
    rw [stair,stair,read_cons,read_cons,residue he,ih (he.sub_right 1)]

theorem stair_control (i : ℤ) (k : ℕ) :
    Good (read m (stair (i+3*k-1) (3*k)) * ((letter m i)⁻¹)^(3*k)) := by
  induction k with
  | zero => simpa only [Nat.cast_zero,mul_zero,stair,read_nil,pow_zero,mul_one] using
      (Good.one (m := m))
  | succ k ih =>
    have he := ((ih.advance i k).advance i k).advance i (k+1)
    let t : ℤ := i + 3*k
    have h : i + 3*((k+1:ℕ):ℤ) = t+3 := by unfold t; omega
    have eqw : stair (i+3*((k+1:ℕ):ℤ)-1) (3*(k+1)) =
        (t+2) :: (t+1) :: t :: stair (t-1) (3*k) := by
      rw [h,show 3*(k+1) = 3*k+1+1+1 by omega,stair,stair,stair]
      simp only [show t+3-1=t+2 by omega,show t+2-1=t+1 by omega,add_sub_cancel_right]
    have hm := slope (m := m) (t+2)
    rw [show t+2-1=t+1 by omega,show t+2+1=t+3 by omega,add_sub_cancel_right] at hm
    rw [eqw,read_cons,read_cons,read_cons,← mul_assoc,hm]
    rw [h] at he
    simp only [show 3*(k+1) = 3*k+1+1+1 by omega,pow_succ,mul_assoc] at he ⊢
    exact he

theorem stair_order (h : ℤ) : read m (stair h (3*m)) ^ m = 1 := by
  let i := h-3*m+1
  have he := stair_control (m := m) i m
  have hp : (letter m i)⁻¹ ^ (3*m) = 1 := by
    rw [Nat.mul_comm,pow_mul,inv_pow,power,inv_one,one_pow]
  rw [show i+3*m-1 = h by unfold i; omega,hp,mul_one] at he
  exact he.order

omit [NeZero m] in
theorem stair_repeat (h : ℤ) (s q : ℕ) (hs : m ∣ s) :
    read m (stair h (s*q)) = read m (stair h s) ^ q := by
  induction q with
  | zero => simp [stair,read_nil]
  | succ q ih =>
    have he : h-s ≡ h [ZMOD m] := by
      apply Int.modEq_iff_dvd.mpr
      rw [sub_sub_cancel]; exact_mod_cast hs
    rw [Nat.mul_succ,Nat.add_comm,stair_add,read_append,stair_residue he,ih,pow_succ']

end Columns

def span (m : ℕ) := 3*m*m

theorem stair_empty (m : ℕ) [NeZero m] (h : ℤ) : Rel m (stair h (span m)) [] := by
  apply Columns.eq.mp
  rw [span,Columns.stair_repeat _ _ _ (dvd_mul_left _ _),Columns.stair_order,Columns.read_nil]

end RegularDissection.Tri
