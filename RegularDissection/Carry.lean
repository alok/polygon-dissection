import RegularDissection.Blocks

/-! The high digit records rotations in the subgroup. -/
noncomputable section
namespace RegularDissection.Blocks
variable {a b : ℕ} [NeZero a] [NeZero b]

@[simp] theorem high_zero : high b (0 : Fin a) = 0 := low_zero

omit [NeZero a] in
theorem high_add (i j : Fin a) : high b (i + j) = high b i + high b j := by
  apply Fin.ext
  rw [Fin.val_add]
  change 0+b*(i+j).val = (0+b*i.val+(0+b*j.val)) % (a*b)
  rw [zero_add,zero_add,zero_add,Fin.val_add,← Nat.mul_add, Nat.mul_comm a,
    Nat.mul_mod_mul_left]

theorem high_neg (i : Fin a) : high b (-i) = -high b i := by
  rw [eq_neg_iff_add_eq_zero,← high_add,neg_add_cancel,high_zero]

private theorem hasCarry (a : ℕ) [NeZero a] (j : Fin b) :
    ∃ i, high b i = low a (j+1) - (1 + low a j) := by
  rw [← ker,map_sub,map_add,layer_low,layer_one,layer_low,add_comm j,sub_self]

def carry (a : ℕ) [NeZero a] (j : Fin b) : Fin a := (hasCarry a j).choose

theorem next_layer (j : Fin b) :
    low a (j+1) = high b (carry a j) + (1 + low a j) :=
  (sub_eq_iff_eq_add.mp (hasCarry a j).choose_spec.symm)

end RegularDissection.Blocks
