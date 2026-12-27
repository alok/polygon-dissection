import RegularDissection.Rotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-! Cyclic indices above the b layers. -/
open scoped Fin.CommRing
namespace RegularDissection.Blocks
variable {a b : ℕ} [NeZero a] [NeZero b]

def layer (a b : ℕ) [NeZero a] [NeZero b] : Fin (a*b) →+ Fin b where
  toFun i := (i.val : Fin b)
  map_zero' := by simp
  map_add' x y := by
    apply Fin.ext
    simp only [Fin.val_natCast, Fin.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_left b a)]
    exact Nat.add_mod _ _ _

@[simp] theorem layer_nat (k : ℕ) : layer a b k = (k : Fin b) := by
  change (((k : Fin (a*b)).val : ℕ) : Fin b) = _
  apply Fin.ext
  rw [Fin.val_natCast,Fin.val_natCast,Fin.val_natCast,Nat.mod_mod_of_dvd _ (dvd_mul_left b a)]

@[simp] theorem layer_one : layer a b 1 = 1 := by simpa using (layer_nat (a := a) (b := b) 1)

def low (a : ℕ) [NeZero a] (j : Fin b) := finProdFinEquiv ((0 : Fin a),j)
def high (b : ℕ) [NeZero b] (i : Fin a) := finProdFinEquiv (i,(0 : Fin b))

@[simp] theorem low_zero : low a (0 : Fin b) = 0 := by
  apply Fin.ext
  change 0+b*0 = (0 : ℕ)
  simp

@[simp] theorem layer_index (i : Fin a) (j : Fin b) :
    layer a b (finProdFinEquiv (i,j)) = j := by
  change ((j.val+b*i.val : ℕ) : Fin b) = j
  apply Fin.ext
  rw [Fin.val_natCast, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

@[simp] theorem layer_low (j : Fin b) : layer a b (low a j) = j := layer_index _ _
@[simp] theorem layer_high (i : Fin a) : layer a b (high b i) = 0 := layer_index _ _

omit [NeZero a] in
theorem high_injective : Function.Injective (high (a := a) b) := by
  intro i j h
  exact congrArg Prod.fst (finProdFinEquiv.injective h)

theorem ker {x : Fin (a*b)} : layer a b x = 0 ↔ ∃ i, high b i = x := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective x
  rw [layer_index]
  constructor
  · rintro rfl
    exact ⟨i,rfl⟩
  rintro ⟨k,hk⟩
  exact congrArg Prod.snd (finProdFinEquiv.injective hk.symm)

/-- A lift of one layer step whose order divides an odd number. -/
theorem odd_lift (hb : Odd b) :
    ∃ (k : Fin (a*b)) (h : ℕ), layer a b k = 1 ∧ Odd h ∧ h • k = 0 := by
  obtain ⟨e,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne a)
  have hp : 2^e ∣ (b+1)^e := pow_dvd_pow_of_dvd (Even.two_dvd hb.add_one) _
  refine ⟨↑((b+1)^e),m*b,?_,hm.mul hb,?_⟩
  · rw [layer_nat,Nat.cast_pow,Nat.cast_add,Fin.natCast_self,Nat.cast_one,zero_add,one_pow]
  rw [nsmul_eq_mul,← Nat.cast_mul]
  apply Fin.ext
  rw [Fin.val_natCast, Fin.val_zero]
  apply Nat.mod_eq_zero_of_dvd
  rw [he, Nat.mul_comm (m*b), ← Nat.mul_assoc]
  exact mul_dvd_mul_right (mul_dvd_mul_right hp m) b

end RegularDissection.Blocks
