import RegularDissection.PairEdges

/-! The half-turn need not belong to the repeating subgroup. Its product
with one step does belong when the subgroup has odd order. -/
noncomputable section
open Pentagon Finset
open OddFour (root polygon)
open scoped ComplexConjugate
namespace RegularDissection.Whole
open Seven Glide

def oddHalf (d : ℕ) := decide (d%2 = 1)

variable {d : ℕ} {r : ℂ} {E : ℂ → ℂ → ℤ}

theorem half (hd : 0 < d) : (root (2*d))^d = -1 := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [OddFour.root_pow,Nat.cast_mul,Nat.cast_ofNat,
    show 2*Real.pi*d/(2*d:ℝ) = Real.pi by field_simp,
    Complex.exp_pi_mul_I]

theorem allowed (hr : r^d = -1) :
    (r^2)^((d+1)/2) = -(if oddHalf d then r else 1) := by
  rw [← pow_mul]
  by_cases h : d%2 = 1
  · rw [show 2*((d+1)/2) = d+1 by omega,pow_succ,hr]
    simp [oddHalf,h]
  · rw [show 2*((d+1)/2) = d by omega,hr]
    simp [oddHalf,h]

theorem rules (hr : r^d = -1)
    (he : ∀ x y, E x y = -E y x) (hl : ∀ a w, Along E a w) :
    Rules r (oddHalf d) (roll r 2 d E) := by
  have hpow : (r^2)^d = 1 := by rw [← pow_mul,mul_comm,pow_mul,hr]; norm_num
  have hs (a b : ℂ) : roll r 2 d E (r^2*a) (r^2*b) = roll r 2 d E a b := by
    let f (i : ℕ) := E (rotate r 2 i a) (rotate r 2 i b)
    have h : f d = f 0 := by simp [f,rotate,hpow]
    have hv := sum_range_sub f d
    rw [sum_sub_distrib,h,sub_self,sub_eq_zero] at hv
    unfold roll
    simpa only [f,rotate,pow_succ,mul_assoc] using hv
  refine ⟨?_,?_,hs,?_⟩
  · intro a w x y z hx hy hz
    have hi (j : ℕ) (p : ℂ) (hp : OnLine a w p) :
        OnLine (rotate r 2 j a) (rotate r 2 j w) (rotate r 2 j p) := by
      obtain ⟨c,rfl⟩ := hp
      exact ⟨c,by unfold rotate; ring⟩
    unfold roll
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => hl _ _ _ _ _ (hi j _ hx) (hi j _ hy) (hi j _ hz)
  · intro a b
    unfold roll
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => he _ _
  · intro a b
    have h (j : ℕ) : roll r 2 d E ((r^2)^j*a) ((r^2)^j*b) = roll r 2 d E a b := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ',mul_assoc,mul_assoc,hs,ih]
    rw [← allowed hr]
    exact h _

theorem rim_eq (r : ℂ) (d k : ℕ) (E : ℂ → ℂ → ℤ) :
    trace r (roll r 2 d E) (rim k) = outline r (2*d) k E := by
  let f (i : ℕ) := E (r^(i+1)*(k:ℂ)) (r^i*(k:ℂ))
  have h : ∑ j ∈ range d, (f (2*j)+f (2*j+1)) = ∑ i ∈ range (2*d), f i := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ,ih,Nat.mul_succ,sum_range_succ,sum_range_succ]
      abel
  rw [outline]
  simp only [power_turn]
  change _ = ∑ i ∈ range (2*d), f i
  rw [← h,roll_trace]
  apply sum_congr rfl
  intro j _
  simp only [trace,rim,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Seven.read,
    pull,rotate,Seven.val,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero,zero_add,f]
  simp only [← pow_mul, pow_add r (2*j)]
  ring_nf

/-- To change the translations or their number, supply the new list of
whole-piece placements and run the same integer test on its boundary. -/
theorem by_pairs {k : ℕ} {u : Circle} {Q : List Tr} {M : List Placement}
    (hn : 3 ≤ 2*d) (hk : 0 < k) (hr : (u:ℂ) = root (2*d))
    (h : positive u Q) (hm : ∀ m ∈ M, Fits u m)
    (hc : cancel (oddHalf d) (table M Q ++ rim k) = true) :
    Dissects (polygon (2*d)) (Seven.prototype u Q k hk)
      (fun i => normalized (s := (k:ℝ)) (by positivity) (family u 2 d M i)) := by
  apply Whole.dissect hn hk hr h hm (rim k) (Whole.rim_eq _ _ _)
  intro z
  have hp : (u:ℂ)^d = -1 := by rw [hr]; exact half (by omega)
  exact (rules hp (crossing_reverse z) (crossing_along z)).balanced (unit_star u) hc

end RegularDissection.Whole
