import RegularDissection.BandGroup

/-! Horizontal bars can change one part of a letter in any of the
m positions while a disjoint part is kept fixed. This forces commutation
of the two contributions at every relative position. -/
noncomputable section
namespace RegularDissection.Bands.Moves
variable {A : Type*} [Zero A] {m : ℕ} [NeZero m] (R : Moves A m)

def base (a : A) : R.Words := R.letter a * (R.letter 0)⁻¹

def slot (i : ℕ) (a : A) : R.Words :=
  R.letter 0 ^ i * R.base a * (R.letter 0 ^ i)⁻¹

@[simp] theorem base_zero : R.base 0 = 1 := mul_inv_cancel _
@[simp] theorem slot_zero (i : ℕ) : R.slot i 0 = 1 := by simp [slot]
@[simp] theorem slot_start (a : A) : R.slot 0 a = R.base a := by simp [slot]

theorem period (i : ℕ) (a : A) : R.slot (i+m) a = R.slot i a := by
  rw [slot,slot,pow_add,R.power,mul_one]

theorem shifted (i j : ℕ) (a : A) :
    R.slot (i+j) a = R.letter 0 ^ i * R.slot j a * (R.letter 0 ^ i)⁻¹ := by
  simp only [slot,pow_add,mul_inv_rev,mul_assoc]

theorem succ (j : ℕ) (a : A) :
    R.slot (j+1) a = R.letter 0 * R.slot j a * (R.letter 0)⁻¹ := by
  rw [Nat.add_comm,R.shifted,pow_one]

def Separate (f g z : A) : Prop :=
  ∀ j l : ℕ, j+1+l=m →
    R.act (List.replicate j f ++ [z] ++ List.replicate l f)
          (List.replicate j 0 ++ [g] ++ List.replicate l 0)

variable {R} {f g z : A}

theorem Separate.ratio (h : R.Separate f g z) {j : ℕ} (hj : j < m) :
    R.letter f ^ j * (R.letter z * (R.letter f)⁻¹) * (R.letter f ^ j)⁻¹ = R.slot j g := by
  let l := m-(j+1)
  have he : j+1+l = m := by dsimp [l]; omega
  have eq := R.acts (h j l he)
  simp only [read_append,read_replicate] at eq
  have ht (a : A) : (R.letter a)⁻¹ * (R.letter a ^ j)⁻¹ = R.letter a ^ l := by
    rw [← mul_inv_rev,← pow_succ,inv_eq_iff_mul_eq_one,← pow_add,he,R.power]
  unfold slot base
  rw [mul_assoc,mul_assoc (R.letter z),ht,mul_assoc,mul_assoc (R.letter g),ht]
  simp only [mul_assoc] at eq ⊢
  exact eq

theorem Separate.first (h : R.Separate f g z) :
    R.letter z * (R.letter f)⁻¹ = R.base g := by
  simpa using h.ratio (Nat.pos_of_ne_zero (NeZero.ne m))

theorem Separate.join (h : R.Separate f g z) : R.base z = R.base g * R.base f := by
  rw [← h.first,base,base,mul_assoc,inv_mul_cancel_left]

theorem Separate.conjugate (h : R.Separate f g z) (j : ℕ) :
    R.letter f ^ j * R.base g * (R.letter f ^ j)⁻¹ = R.slot j g := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < m
    · rw [← h.first]; exact h.ratio hj
    have hm := Nat.pos_of_ne_zero (NeZero.ne m)
    have he := ih (j-m) (by omega)
    conv => lhs; rw [show j=j-m+m by omega,pow_add,R.power,mul_one]
    rw [he,← R.period (j-m),Nat.sub_add_cancel (le_of_not_gt hj)]

theorem Separate.commutes (h : R.Separate f g z) (j : ℕ) : Commute (R.base f) (R.slot j g) := by
  have hh : ∀ i : ℕ, Commute (R.base f) (R.slot (i+1) g) := by
    intro i
    have hh' : R.letter f * R.slot i g * (R.letter f)⁻¹ = R.slot (i+1) g := by
      rw [← h.conjugate (i+1),← h.conjugate i,pow_succ',mul_inv_rev]
      simp only [mul_assoc]
    change R.base f * R.slot (i+1) g = R.slot (i+1) g * R.base f
    conv => lhs; rw [R.succ,base]; simp only [mul_assoc,inv_mul_cancel_left]
    conv => rhs; rw [← hh',base]; simp only [mul_assoc,inv_mul_cancel_left]
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j+m),R.period] using hh (j+m-1)

end RegularDissection.Bands.Moves
