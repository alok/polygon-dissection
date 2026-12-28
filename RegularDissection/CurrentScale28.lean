import RegularDissection.CurrentRange28

open scoped Classical
noncomputable section
namespace RegularDissection.Threshold

theorem ceil_square (p d : ℕ) (hd : 0 < d) {a : ℕ}
    (h : ⌈Real.sqrt ((p:ℝ) / d)⌉₊ ≤ a) : p ≤ d*a^2 := by
  have g : Real.sqrt ((p:ℝ) / d) ≤ a := (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  have q := (div_le_iff₀ (by positivity : (0:ℝ) < d)).mp (Real.sqrt_le_iff.mp g).2
  rw [mul_comm] at q
  exact_mod_cast q

theorem scale32 (k : ℕ) (low : lowerBand 32768) (high : upperBand 98304 32) :
    Scale k (max 32768 ⌈Real.sqrt ((↑(32*(k-6):ℕ):ℝ) / 27)⌉₊) := by
  apply all_scales low high (le_max_left _ _)
  · have a := le_max_left 32768 ⌈Real.sqrt ((↑(32*(k-6):ℕ):ℝ) / 27)⌉₊
    omega
  apply ceil_square _ 27 (by decide)
  norm_num only [Nat.cast_ofNat]
  exact le_max_right _ _

/-- The sharp scale exists as soon as the two bands are available. -/
theorem sharp32 (k : ℕ) (low : lowerBand 32768) (high : upperBand 98304 32) :
    ∃ a : ℕ, Sharp k a ∧ a ≤ max 32768 ⌈Real.sqrt ((↑(32*(k-6):ℕ):ℝ) / 27)⌉₊ := by
  let b := max 32768 ⌈Real.sqrt ((↑(32*(k-6):ℕ):ℝ) / 27)⌉₊
  have hb : 0 < b ∧ Scale k b := ⟨lt_of_lt_of_le (by decide) (le_max_left _ _),
    scale32 k low high⟩
  have e : ∃ a, 0 < a ∧ Scale k a := ⟨b,hb⟩
  exact ⟨Nat.find e,⟨(Nat.find_spec e).1,(Nat.find_spec e).2,
    fun a ha sa => Nat.find_min' e ⟨ha,sa⟩⟩,Nat.find_min' e hb⟩

theorem scale_factor {k B d : ℕ} (hk : 0 < k) (low : lowerBand 32768)
    (high : upperBand B d) :
    let ν := firstMiss k hk
    Scale k (max 32768 (max ⌈(B:ℝ)/ν⌉₊ ⌈Real.sqrt ((↑(d*(k-2*ν):ℕ):ℝ) / ↑(ν^3:ℕ))⌉₊)) := by
  intro ν
  have pos : 0 < ν := (Nat.find_spec (missing hk)).1
  apply scaled (r:=ν) low high (before hk) (le_max_left _ _)
  · have aux {a : ℕ} (h : ⌈(B:ℝ)/ν⌉₊ ≤ a) : B ≤ ν*a := by
      have p : (B:ℝ)/ν ≤ a := (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
      have q := (div_le_iff₀ (by positivity : (0:ℝ) < ν)).mp p
      rw [mul_comm] at q
      exact_mod_cast q
    exact aux ((le_max_left _ _).trans (le_max_right _ _))
  exact ceil_square _ _ (pow_pos pos 3) ((le_max_right _ _).trans (le_max_right _ _))

end RegularDissection.Threshold
