import RegularDissection.BandSeparate

/-! The first patch of a transverse bar may be exchanged for patches
away from it. Its contribution then commutes with anything supported
on the first patch, too. -/
noncomputable section
namespace RegularDissection.Bands.Moves
variable {A : Type*} [Zero A] {m : ℕ} [NeZero m] {R : Moves A m}

theorem commute_shift {u v b : R.Words} (h : Commute u v) :
    Commute (b*u*b⁻¹) (b*v*b⁻¹) := by
  change _ * _ = _ * _
  simp only [mul_assoc,inv_mul_cancel_left]
  rw [← mul_assoc u,← mul_assoc v,h.eq]

theorem commute_all {u v : A} (h : ∀ j, Commute (R.base u) (R.slot j v)) (i j : ℕ) :
    Commute (R.slot i u) (R.slot j v) := by
  have hk : i ≤ j + m*i := le_trans
    (Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero (NeZero.ne m))) (Nat.le_add_left _ _)
  have he : R.slot (j + m*i) v = R.slot j v := by
    rw [slot,slot,pow_add,pow_mul,R.power,one_pow,mul_one]
  rw [← he,← Nat.add_sub_of_le hk,R.shifted]
  exact commute_shift (h _)

variable (R)

def carry (i : ℕ) (w : List A) :=
  R.letter 0 ^ i * R.read w * (R.letter 0 ^ (i + w.length))⁻¹

theorem carry_nil (i : ℕ) : R.carry i [] = 1 := by simp [carry,read_nil]

theorem carry_cons (i : ℕ) (a : A) (u : List A) :
    R.carry i (a::u) = R.slot i a * R.carry (i+1) u := by
  unfold carry slot base
  rw [List.length_cons,show i+(u.length+1)=i+1+u.length by omega,R.read_cons,pow_succ]
  simp only [mul_assoc,inv_mul_cancel_left]

theorem carry_shift (i : ℕ) (w : List A) :
    R.carry i w = R.letter 0 ^ i * R.carry 0 w * (R.letter 0 ^ i)⁻¹ := by
  simp [carry,pow_add,mul_inv_rev,mul_assoc]

theorem carry_commutes {w : List A} {g : A}
    (h : ∀ a ∈ w, ∀ k, Commute (R.base a) (R.slot k g)) (i j : ℕ) :
    Commute (R.carry i w) (R.slot j g) := by
  induction w generalizing i with
  | nil => rw [R.carry_nil]; exact Commute.one_left _
  | cons a w ih =>
    rw [R.carry_cons]
    exact (commute_all (h _ List.mem_cons_self) _ _).mul_left
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _)

theorem carry_eq {u v : List A} (h : R.act u v) (i : ℕ) : R.carry i u = R.carry i v := by
  rw [carry,carry,R.acts h,R.size h]

theorem transfer {f g a z : A} {u v : List A} (h : R.act u (z::v))
    (hs : R.Separate a f z)
    (hu : ∀ t ∈ u, ∀ k, Commute (R.base t) (R.slot k g))
    (hv : ∀ t ∈ a::v, ∀ k, Commute (R.base t) (R.slot k g))
    (j : ℕ) : Commute (R.base f) (R.slot j g) := by
  have he : R.carry 0 u = R.base f * R.carry 0 (a::v) := by
    rw [R.carry_eq h,R.carry_cons,R.carry_cons,slot_start,slot_start,hs.join,mul_assoc]
  rw [eq_mul_inv_iff_mul_eq.mpr he.symm]
  exact (R.carry_commutes hu 0 j).mul_left ((R.carry_commutes hv 0 j).inv_left)

end RegularDissection.Bands.Moves
