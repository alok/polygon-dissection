import RegularDissection.BandMoves

/-! The stable quotient is a group. Equality of two equal-length words
gives a physical realization with a fixed reserve on either side. -/
noncomputable section
namespace RegularDissection.Bands.Moves
variable {A : Type*} [Zero A] {m : ℕ} (R : Moves A m)

def setoid : Setoid (List A) where
  r := R.Stable
  iseqv := ⟨fun _ => R.stable (R.refl _),R.stable_symm,R.stable_trans⟩

def Words := Quotient R.setoid

def read (w : List A) : R.Words := Quotient.mk R.setoid w

theorem eq {u v : List A} : R.read u = R.read v ↔ R.Stable u v :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ R.setoid u v h⟩

theorem acts {u v : List A} (h : R.act u v) : R.read u = R.read v := R.eq.mpr (R.stable h)

theorem recover {u v : List A} (h : R.read u = R.read v) (he : u.length = v.length) :
    ∃ k, R.act (pad m k ++ u) (pad m k ++ v) ∧ R.act (u ++ pad m k) (v ++ pad m k) := by
  obtain ⟨k,l,h⟩ := R.eq.mp h
  have hs := R.size h
  simp only [List.length_append,pad_len,he] at hs
  have hp : pad (A := A) m k = pad m l := by unfold pad; rw [Nat.add_right_cancel hs]
  rw [← hp] at h
  exact ⟨k,h,R.trans (R.slide u k) (R.trans h (R.symm (R.slide v k)))⟩

instance : One R.Words := ⟨R.read []⟩

instance : Mul R.Words where
  mul u v := Quotient.liftOn₂ u v (fun w z => R.read (w++z))
    fun _ _ _ _ h k => R.eq.mpr (R.stable_append h k)

theorem surjective : Function.Surjective R.read := fun w => Quotient.exists_rep w

theorem read_nil : R.read [] = 1 := rfl

theorem read_append (u v : List A) : R.read (u++v) = R.read u * R.read v := rfl

instance : Monoid R.Words where
  mul_assoc u v w := by
    obtain ⟨u,rfl⟩ := R.surjective u
    obtain ⟨v,rfl⟩ := R.surjective v
    obtain ⟨w,rfl⟩ := R.surjective w
    rw [← R.read_append,← R.read_append,← R.read_append,← R.read_append,List.append_assoc]
  one_mul x := by obtain ⟨u,rfl⟩ := R.surjective x; rfl
  mul_one x := by
    obtain ⟨u,rfl⟩ := R.surjective x
    rw [← R.read_nil,← R.read_append,List.append_nil]

def letter (a : A) : R.Words := R.read [a]

theorem read_cons (a : A) (w : List A) : R.read (a :: w) = R.letter a * R.read w := rfl

theorem read_replicate (n : ℕ) (a : A) :
    R.read (List.replicate n a) = R.letter a ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => rw [List.replicate_succ,R.read_cons,ih,pow_succ']

theorem power (a : A) : R.letter a ^ m = 1 := by
  rw [← R.read_replicate]
  exact R.eq.mpr (R.erase _)

theorem left_inverse [NeZero m] (w : R.Words) : ∃ v, v*w = 1 := by
  obtain ⟨u,rfl⟩ := R.surjective w
  induction u with
  | nil => exact ⟨1,one_mul _⟩
  | cons i u ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v*R.letter i^(m-1),?_⟩
    rw [R.read_cons,← mul_assoc,mul_assoc v,← pow_succ,Nat.sub_add_cancel
      (Nat.pos_of_ne_zero (NeZero.ne m)),R.power,mul_one,hv]

instance [NeZero m] : Group R.Words where
  inv u := (R.left_inverse u).choose
  inv_mul_cancel u := (R.left_inverse u).choose_spec

end RegularDissection.Bands.Moves
