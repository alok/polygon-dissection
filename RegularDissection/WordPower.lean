import RegularDissection.ThreeStep

/-! Control the product of a descending block without taking a normal
subgroup quotient. The invariant keeps only two elementary conditions. -/
noncomputable section
namespace RegularDissection.Tri.Columns
variable {m : ℕ} [NeZero m] {x y : Columns m}

theorem period_eq (i j : ℤ) : period m i = period m j := by
  have h {a b : ℤ} (hab : a ≤ b) : period m b = period m a := by
    have he : b = a + (↑(b-a).toNat:ℤ) := by omega
    exact he.symm ▸ (period_shift (m := m) a (b-a).toNat)
  exact (le_total i j).elim (fun hi => (h hi).symm) h

structure Good (x : Columns m) : Prop where
  order : x ^ m = 1
  comm : ∀ i, Commute x (delta m i)

theorem Good.one : Good (1 : Columns m) :=
  ⟨one_pow _,fun _ => Commute.one_left _⟩

theorem Good.cycle (i : ℤ) : Good (period m i) :=
  ⟨period_order i,fun j => period_commute i j (period_eq _ _) (period_eq _ _)⟩

theorem Good.combine (hx : Good x) (hy : Good y) (hc : Commute x y) : Good (x*y) :=
  ⟨by rw [hc.mul_pow,hx.order,hy.order,one_mul],fun i => (hx.comm i).mul_left (hy.comm i)⟩

theorem Good.pow (hx : Good x) (k : ℕ) : Good (x^k) :=
  ⟨by rw [← pow_mul,mul_comm,pow_mul,hx.order,one_pow],fun i => (hx.comm i).pow_left _⟩

theorem Good.comm_period (hx : Good x) (i : ℤ) :
    Commute x (period m i) := by
  have h := (hx.comm (i+3)).mul_right ((hx.comm (i+2)).mul_right (hx.comm (i+1)))
  simp only [delta,show i+3-1=i+2 by omega,show i+2-1=i+1 by omega,
    add_sub_cancel_right,mul_assoc,inv_mul_cancel_left] at h
  exact h

theorem Good.diff (hx : Good x) (i j : ℤ) :
    Commute x ((letter m i)⁻¹ * letter m j) := by
  have step (a : ℤ) (n : ℕ) : Commute x ((letter m a)⁻¹ * letter m (a+n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := ih.mul_right (hx.comm (a+n+2))
      rw [delta_next,← mul_assoc,mul_inv_cancel_right] at h
      rw [Nat.cast_succ,← add_assoc]
      exact h
  by_cases hi : i ≤ j
  · simpa only [show i+((j-i).toNat:ℤ) = j by omega] using step i (j-i).toNat
  have h := (step j (i-j).toNat).inv_right
  rw [show j+((i-j).toNat:ℤ) = i by omega,mul_inv_rev,inv_inv] at h
  exact h

theorem Good.conjugate (hx : Good x) (i : ℤ) :
    Good (letter m i * x * (letter m i)⁻¹) := by
  let f := MulAut.conj (letter m i)
  change Good (f x)
  refine ⟨by rw [← map_pow,hx.order,map_one],?_⟩
  intro j
  have h : Commute x (f.symm (delta m j)) := by
    have e := (hx.diff i j).mul_right (hx.diff (j-1) i)
    simpa only [f,MulAut.conj_symm_apply,delta,mul_assoc] using e
  simpa only [MulEquiv.apply_symm_apply] using h.map f

theorem Good.advance (hx : Good x) (i : ℤ) (k : ℕ) :
    Good (letter m (i+3*k) * x * (letter m i)⁻¹) := by
  rw [period_power,mul_assoc,mul_assoc]
  have hy := hx.conjugate i
  rw [mul_assoc] at hy
  exact ((Good.cycle i).pow _).combine hy ((hy.comm_period i).symm.pow_left _)

end RegularDissection.Tri.Columns
