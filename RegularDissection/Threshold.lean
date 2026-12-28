import RegularDissection.DividesFourSides

/- The nontrivial instances use exactly the original CanDissect predicate. -/
namespace RegularDissection.Threshold

def Scale (k a : ℕ) : Prop :=
  ∀ n t : ℕ, 3 ≤ n*t → 2 ≤ k*t → a ≤ t → CanDissect (n*t) (k*t)

def Bound (L K : ℕ) : Prop :=
  ∀ N M : ℕ, 3 ≤ N → 2 ≤ M → M ∣ L*N → K ≤ M → CanDissect N M

/-- The least positive uniform scale. No hypothesis of coprimality. -/
def Sharp (k a : ℕ) : Prop :=
  0 < a ∧ Scale k a ∧ ∀ b : ℕ, 0 < b → Scale k b → a ≤ b

theorem normalize {N M L : ℕ} (hN : 3 ≤ N) (hM : 2 ≤ M) (h : M ∣ L*N) :
    ∃ n k t : ℕ, 0 < k ∧ k ∣ L ∧ n*t = N ∧ k*t = M := by
  let t := Nat.gcd M N
  have ht : 0 < Nat.gcd M N := Nat.gcd_pos_of_pos_right M (by omega)
  have hn : N/t*t = N := Nat.div_mul_cancel (Nat.gcd_dvd_right M N)
  have hm : M/t*t = M := Nat.div_mul_cancel (Nat.gcd_dvd_left M N)
  have hp : 0 < M/t := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,zero_mul] at hm
    omega
  refine ⟨N/t,M/t,t,hp,?_,hn,hm⟩
  obtain ⟨j,hj⟩ := h
  apply (Nat.coprime_div_gcd_div_gcd ht).dvd_of_dvd_mul_left
  refine ⟨j,Nat.eq_of_mul_eq_mul_left ht ?_⟩
  rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right M N),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left M N),mul_comm N L,hj]

theorem lift {k n t L : ℕ} (hd : k ∣ L) : k*t ∣ L*(n*t) := by
  obtain ⟨q,rfl⟩ := hd
  exact ⟨q*n, by ring⟩

/-- Any family of uniform bounds suffices. The geometric proof is independent of L. -/
theorem of_scales {L K : ℕ} {A : ℕ → ℕ}
    (hs : ∀ k, 0 < k → k ∣ L → Scale k (A k))
    (hu : ∀ k, 0 < k → k ∣ L → k*(A k-1) < K) : Bound L K := by
  intro N M hN hM hd hK
  obtain ⟨n,k,t,hk,hl,rfl,rfl⟩ := normalize hN hM hd
  apply hs k hk hl n t hN hM
  by_contra! hu'
  exact (not_le_of_gt (hu k hk hl)) (hK.trans (Nat.mul_le_mul_left _ (by omega)))

/-- Equivalently, the least positive bound is one plus the maximum
of k*(A k - 1) over divisors k of L. -/
theorem sharp_iff {L K : ℕ} {A : ℕ → ℕ} (hK : 0 < K)
    (hs : ∀ k, 0 < k → k ∣ L → Sharp k (A k)) :
    Bound L K ↔ ∀ k, 0 < k → k ∣ L → k*(A k-1) < K := by
  refine ⟨?_, of_scales (fun k hk hd => (hs k hk hd).2.1)⟩
  intro h k hk hd
  by_contra! hu
  have hp : 0 < A k-1 := by
    by_contra! hz
    have hz' : A k-1 = 0 := by omega
    rw [hz', mul_zero] at hu
    omega
  have h' : Scale k (A k-1) := by
    intro n t hn hm ht
    exact h _ _ hn hm (lift hd) (hu.trans (Nat.mul_le_mul_left k ht))
  have := (hs k hk hd).2.2 _ hp h'
  omega

theorem sharp_of_dvd_four {k : ℕ} (hd : k ∣ 4) : Sharp k 1 := by
  refine ⟨by decide, ?_, fun _ h _ => h⟩
  intro n t hn hm _
  exact divides_four_sides _ _ hn hm (lift hd)

end RegularDissection.Threshold

