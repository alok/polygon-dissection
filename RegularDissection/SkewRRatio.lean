import RegularDissection.SkewRPrime

namespace RegularDissection.Progressions.Skew
variable {p g q : ℕ}

theorem at_most_two (hg : 2 ∣ g) (h0 : 0 < g) (hq : 0 < q)
    (h : (q*g).totient ≤ 2*g.totient) :
    q=1 ∨ q=2 ∨ q=3 ∧ ¬3 ∣ g := by
  by_cases hq' : q=1
  · exact Or.inl hq'
  obtain ⟨p,hp,d,hd⟩ := Nat.exists_prime_and_dvd hq'
  rw [hd,Nat.mul_assoc] at h
  have hφ := Nat.totient_pos.mpr h0
  have h₁ := prime_growth (dvd_mul_of_dvd_right hg d) hp
  have he : d=1 := by
    have hd' : d ≠ 0 := fun e => by simp [e] at hd;omega
    by_contra hne
    have := double_growth hg h0 (show 1<d by omega)
    omega
  subst d
  simp only [Nat.one_mul,Nat.mul_one] at h h₁ hd
  have := Nat.le_of_mul_le_mul_right (h₁.2.trans h) hφ
  have := hp.two_le
  rcases show p=2 ∨ p=3 by omega with rfl|rfl
  · omega
  refine Or.inr (Or.inr ⟨hd,fun hdv => ?_⟩)
  rw [Nat.totient_mul_of_dvd hdv] at h
  omega

theorem at_most_four (hg : 2 ∣ g) (h0 : 0 < g) (hq : 0 < q)
    (h : (q*g).totient ≤ 4*g.totient) :
    q≤4 ∨ (q=5 ∧ ¬5 ∣ g) ∨ (q=6 ∧ ¬3 ∣ g) := by
  by_cases hq' : q=1
  · omega
  obtain ⟨p,hp,d,hd⟩ := Nat.exists_prime_and_dvd hq'
  rw [hd,Nat.mul_assoc] at h
  have hφ := Nat.totient_pos.mpr h0
  obtain ⟨h₁,h₂⟩ := prime_growth (dvd_mul_of_dvd_right hg d) hp
  have hd' : 0 < d := Nat.pos_of_ne_zero (fun e => by simp [e] at hd;omega)
  by_cases hde : d=1
  · subst d
    simp only [Nat.one_mul,Nat.mul_one] at h h₂ hd
    have := Nat.le_of_mul_le_mul_right (h₂.trans h) hφ
    by_cases he : p=5
    · rw [he] at h hd
      refine Or.inr (Or.inl ⟨hd,fun hdv => ?_⟩)
      rw [Nat.totient_mul_of_dvd hdv] at h
      omega
    omega
  have h₃ := double_growth hg h0 (show 1<d by omega)
  have h₄ := at_most_two hg h0 hd' (by omega)
  have h₅ := at_most_two (dvd_mul_of_dvd_right hg d) (Nat.mul_pos hd' h0) hp.pos
    (show (p*(d*g)).totient ≤ 2*(d*g).totient by omega)
  have := hp.two_le
  rcases h₄ with h1|rfl|⟨rfl,h3⟩
  · contradiction
  · rcases h₅ with h1|rfl|⟨rfl,h3⟩
    · omega
    · omega
    exact Or.inr (Or.inr ⟨hd,fun hz => h3 (dvd_mul_of_dvd_right hz 2)⟩)
  rcases h₅ with h1|rfl|⟨rfl,hg'⟩
  · omega
  · exact Or.inr (Or.inr ⟨hd,h3⟩)
  exact (hg' (dvd_mul_right _ _)).elim

end RegularDissection.Progressions.Skew
