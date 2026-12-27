import RegularDissection.RadialFan

/-! Choose a frequency so that the third direction advances the
fractional part by between one sixth and one quarter. No simultaneous
approximation or case distinction by the length of a chain is needed. -/
noncomputable section
namespace RegularDissection.Stars
open Real

def gap (n : ℕ) : ℝ := 2 - 2*cos (2*π/n)
def Frequency (δ : ℝ) :=
  0 ≤ δ ∧ δ ≤ 1/2 ∧ ∃ (m z : ℤ) (η : ℝ), m ≠ 0 ∧ -(m:ℝ)*δ = η+z ∧ 1/6 ≤ η ∧ η ≤ 1/4

theorem small_frequency {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/8) : Frequency δ := by
  refine ⟨hd.le,by linarith,?_⟩
  by_cases h : 1/12 ≤ δ
  · exact ⟨-2,0,2*δ,by decide,by norm_num,by linarith,by linarith⟩
  let k := ⌊(1/6)/δ⌋
  have hf := (le_div_iff₀ hd).mp (Int.floor_le ((1/6)/δ))
  have hc := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one ((1/6)/δ))
  have hk : 0 ≤ k := Int.floor_nonneg.mpr (by positivity)
  refine ⟨-(k+1),0,((k:ℝ)+1)*δ,by omega,by push_cast; ring,?_,?_⟩
  · exact hc.le
  · unfold k
    linarith

theorem long_frequency {n : ℕ} (hn : 18 ≤ n) : Frequency (gap n) := by
  let x := 2*π/n
  have hn' : (18:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < x := by unfold x; positivity
  have hx : x ≤ π/9 := by
    unfold x
    rw [div_le_iff₀ (by linarith : (0:ℝ) < n)]
    nlinarith [pi_pos]
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have h₁ : cos x < 1 := by
    simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) hpos
  have h₃ := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 3*x)
    (by linarith [pi_pos] : π/3 ≤ π) (by linarith)
  rw [cos_pi_div_three,cos_three_mul] at h₃
  have hb : 15/16 < cos x := by
    by_contra! h
    have ha : 0 ≤ 4*((cos x)^2+(15/16)*cos x+(15/16)^2)-3 := by nlinarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha]
  apply small_frequency
  · change 0 < 2-2*cos x
    linarith
  · change 2-2*cos x ≤ 1/8
    linarith

theorem twelve_frequency : Frequency (gap 12) := by
  have hx : gap 12 = 2-Real.sqrt 3 := by
    simp only [gap,Nat.cast_ofNat,show 2*π/12 = π/6 by ring,cos_pi_div_six]
    ring
  rw [hx]
  have ha := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hb := Real.sqrt_nonneg 3
  refine ⟨by nlinarith,by nlinarith,3,-1,3*Real.sqrt 3-5,by decide,by push_cast; ring,?_,?_⟩
  · nlinarith
  · nlinarith

theorem six_gap : gap 6 = 1 := by
  simp only [gap,Nat.cast_ofNat,show 2*π/6 = π/3 by ring,cos_pi_div_three]
  norm_num

end RegularDissection.Stars
