import RegularDissection.SevenEdges

/-! Average the crossing number by the rotations through three sectors.
One finite coefficient check then applies to every orbit length. -/
noncomputable section
open Pentagon Finset
open OddFour (root)
open scoped ComplexConjugate
namespace RegularDissection.Seven
open Glide

def rot (r : ℂ) (j : ℕ) (z : ℂ) := (r^3)^j * z

def orbit (r : ℂ) (d : ℕ) (E : ℂ → ℂ → ℤ) (z w : ℂ) :=
  ∑ j ∈ range d, E (rot r j z) (rot r j w)

variable {t : ℕ} {r : ℂ} {E : ℂ → ℂ → ℤ}

theorem turn_cycle (ht : 0 < t) :
    (root (6*t)^3)^t = -1 := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  rw [← pow_mul,OddFour.root_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,
    show 2*Real.pi*(3*t)/(6*t:ℝ) = Real.pi by field_simp; ring,
    Complex.exp_pi_mul_I]

theorem orbit_laws (hr : (r^3)^t = -1)
    (he : ∀ x y, E x y = -E y x) (hl : ∀ a w, Along E a w) :
    Laws r (orbit r (2*t) E) := by
  have hpow : (r^3)^(2*t) = 1 := by rw [mul_comm,pow_mul,hr]; norm_num
  have hs (a b : ℂ) : orbit r (2*t) E (r^3*a) (r^3*b) = orbit r (2*t) E a b := by
    let f (i : ℕ) := E (rot r i a) (rot r i b)
    have h : f (2*t) = f 0 := by simp [f,rot,hpow]
    have hv := sum_range_sub f (2*t)
    rw [sum_sub_distrib,h,sub_self,sub_eq_zero] at hv
    unfold orbit
    simpa only [f,rot,pow_succ,mul_assoc] using hv
  refine ⟨?_,?_,?_,hs⟩
  · intro a w x y z hx hy hz
    have hi (j : ℕ) (p : ℂ) (hp : OnLine a w p) :
        OnLine (rot r j a) (rot r j w) (rot r j p) := by
      obtain ⟨c,rfl⟩ := hp
      exact ⟨c,by unfold rot; ring⟩
    unfold orbit
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => hl _ _ _ _ _ (hi j _ hx) (hi j _ hy) (hi j _ hz)
  · intro a b
    unfold orbit
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => he _ _
  · intro a b
    have h (j : ℕ) : orbit r (2*t) E ((r^3)^j*a) ((r^3)^j*b) =
        orbit r (2*t) E a b := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ',mul_assoc,mul_assoc,hs,ih]
    simpa only [hr,neg_one_mul] using h t

theorem orbit_trace (r : ℂ) (d : ℕ) (E : ℂ → ℂ → ℤ) (L : List Seg) :
    trace r (orbit r d E) L = ∑ j ∈ range d, trace r (pull (rot r j) E) L := by
  induction L with
  | nil => simp [trace]
  | cons a l ih =>
    simp only [trace,List.map_cons,List.sum_cons,sum_add_distrib]
    unfold trace at ih
    rw [ih]
    rfl

theorem rim_eq (r : ℂ) (d k : ℕ) (E : ℂ → ℂ → ℤ) :
    trace r (orbit r d E) (rims k) = outline r (3*d) k E := by
  let f (i : ℕ) := E (r^(i+1)*(k:ℂ)) (r^i*(k:ℂ))
  have h : ∑ j ∈ range d, (f (3*j)+f (3*j+1)+f (3*j+2)) = ∑ i ∈ range (3*d), f i := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ,ih,Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ]
      abel
  rw [outline]
  simp only [power_turn]
  change _ = ∑ i ∈ range (3*d), f i
  rw [← h,orbit_trace]
  apply sum_congr rfl
  intro j _
  simp only [trace,rims,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,read,
    pull,rot,val,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero,zero_add,f]
  simp only [← pow_mul, pow_add r (3*j)]
  ring_nf

end RegularDissection.Seven
