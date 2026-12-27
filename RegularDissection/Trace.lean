import RegularDissection.Blocks

/-! Follow successive rotated copies of a vector until its sum returns to zero. -/
noncomputable section
open Pentagon
open OddFour (root)
open scoped Fin.CommRing Fin.NatCast

namespace RegularDissection
variable {n a b : ℕ}

theorem spin_injective {v : Plane} (hv : v ≠ 0) : Function.Injective (fun i : Fin n => spin i v) := by
  obtain ⟨z,rfl⟩ := complexToPlane.surjective v
  have hz : z ≠ 0 := by rintro rfl; exact hv (map_zero _)
  intro i j hij
  simp only [spin_complex] at hij
  have h : IsPrimitiveRoot (root n) n := Complex.isPrimitiveRoot_exp n i.pos.ne'
  exact Fin.ext (h.pow_inj i.isLt j.isLt (mul_right_cancel₀ hz (complexToPlane.injective hij)))

namespace Blocks
variable [NeZero n]

def trace (k : Fin n) (v : Plane) : ℕ → Plane
  | 0 => 0
  | t+1 => trace k v t + spin (-(t • k)) v

theorem telescope (k : Fin n) (v : Plane) (t : ℕ) :
    spin (-k) (trace k v t) + v = trace k v t + spin (-(t • k)) v := by
  induction t with
  | zero => simp [trace]
  | succ t ih =>
    rw [trace,map_add,add_right_comm,ih,← spin_add,succ_nsmul,neg_add_rev]

theorem trace_zero {k : Fin n} (hk : k ≠ 0) (v : Plane) {t : ℕ} (ht : t • k = 0) :
    trace k v t = 0 := by
  have h := telescope k v t
  rw [ht,neg_zero,spin_zero,add_left_inj] at h
  by_contra he
  apply neg_ne_zero.mpr hk
  exact spin_injective he (h.trans (spin_zero _).symm)

variable [NeZero a] [NeZero b]

def walk (k : Fin (a*b)) (v : Plane) (t : ℕ) : Equiv.Perm (Plane × Fin b) where
  toFun p := (p.1 + spin (-low a p.2) (trace k v t),p.2 + (t : Fin b))
  invFun p := (p.1 - spin (-low a (p.2 - (t : Fin b))) (trace k v t),p.2 - (t : Fin b))
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem walk_closed {k : Fin (a*b)} (hb : 3 ≤ b) (hk : layer a b k = 1)
    (v : Plane) {t : ℕ} (ht : t • k = 0) : walk k v t = walk k v 0 := by
  have ht' : (t : Fin b) = 0 := by
    have he := congrArg (layer a b) ht
    rwa [map_nsmul,hk,map_zero,nsmul_eq_mul,mul_one] at he
  have hne : k ≠ 0 := by
    intro e
    rw [e,map_zero] at hk
    have h := congrArg Fin.val hk
    rw [Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < b)] at h
    omega
  ext p : 1
  change (p.1 + spin (-low a p.2) (trace k v t),p.2 + (t : Fin b)) = (p.1 + spin (-low a p.2) (trace k v 0),p.2 + ((0 : ℕ) : Fin b))
  rw [trace_zero hne v ht,ht',trace,Nat.cast_zero]

theorem walk_step {k : Fin (a*b)} (hk : layer a b k = 1) (v : Plane) (t : ℕ) (p : Plane × Fin b) :
    ∃ i : Fin a, walk k v (t+1) p =
      ((walk k v t p).1 + spin (-low a (walk k v t p).2) (spin (high b i) v),
       (walk k v t p).2 + 1) := by
  have hh : layer a b (low a (p.2+(t : Fin b)) - (low a p.2 + t • k)) = 0 := by
    rw [map_sub,map_add,map_nsmul,layer_low,layer_low,hk,nsmul_eq_mul,mul_one,sub_self]
  obtain ⟨i,hi⟩ := ker.mp hh
  refine ⟨i,?_⟩
  simp only [walk,Equiv.coe_fn_mk,trace,map_add,← spin_add,hi,Nat.cast_add,Nat.cast_one,add_assoc]
  rw [sub_eq_add_neg,neg_add_cancel_left,neg_add]

end Blocks
end RegularDissection
