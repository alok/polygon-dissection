import RegularDissection.StripGrid28

open scoped Classical
namespace RegularDissection.Frame

variable {A F c : ℝ}

/-- One residual coordinate moves toward zero. When the two remaining
    corrections have opposite vertical signs, prefer the centre. -/
def move28 (c y : ℝ) (m n m' n' : ℤ) : Prop :=
  (0 < m ∧ m' = m-1 ∧ n' = n ∧ (0 < n → c ≤ y)) ∨
  (m < 0 ∧ m' = m+1 ∧ n' = n ∧ (n < 0 → y ≤ c)) ∨
  (0 < n ∧ n' = n-1 ∧ m' = m ∧ (0 < m → y ≤ c)) ∨
  (n < 0 ∧ n' = n+1 ∧ m' = m ∧ (m < 0 → c ≤ y))

/-- Even the forced moves point towards the centre. -/
theorem vertical28 {t : ℝ} {m n m' n' : ℤ} (hf : 0 < F)
    (ht : |t-c| ≤ F) (h : move28 c (t+((m:ℝ)-n)*F) m n m' n') :
    (c ≤ t+((m:ℝ)-n)*F ∧ t+((m':ℝ)-n')*F = t+((m:ℝ)-n)*F-F) ∨
    (t+((m:ℝ)-n)*F ≤ c ∧ t+((m':ℝ)-n')*F = t+((m:ℝ)-n)*F+F) := by
  have hd (w : n+1 ≤ m) : c ≤ t+((m:ℝ)-n)*F := by
    have hw : (n:ℝ)+1 ≤ m := by exact_mod_cast w
    linarith [(abs_le.mp ht).1, mul_le_mul_of_nonneg_right hw hf.le]
  have hu (w : m+1 ≤ n) : t+((m:ℝ)-n)*F ≤ c := by
    have hw : (m:ℝ)+1 ≤ n := by exact_mod_cast w
    linarith [(abs_le.mp ht).2, mul_le_mul_of_nonneg_right hw hf.le]
  rcases h with ⟨hm,e,f,g⟩|⟨hm,e,f,g⟩|⟨hn,e,f,g⟩|⟨hn,e,f,g⟩
  · refine Or.inl ⟨?_, by rw [e,f]; push_cast; ring⟩
    by_cases b : 0 < n
    · exact g b
    · exact hd (by omega)
  · refine Or.inr ⟨?_, by rw [e,f]; push_cast; ring⟩
    by_cases b : n < 0
    · exact g b
    · exact hu (by omega)
  · refine Or.inr ⟨?_, by rw [e,f]; push_cast; ring⟩
    by_cases b : 0 < m
    · exact g b
    · exact hu (by omega)
  · refine Or.inl ⟨?_, by rw [e,f]; push_cast; ring⟩
    by_cases b : m < 0
    · exact g b
    · exact hd (by omega)

/-- Any finite prefix. No need to specify the horizontal tie-break
    or assume arrival at the target. -/
structure Walk28 (F c : ℝ) where
  t : ℝ × ℝ
  m : ℕ → ℤ
  n : ℕ → ℤ
  len : ℕ
  inside : |t.2-c| ≤ F
  step : ∀ k < len, move28 c (t.2+((m k:ℝ)-n k)*F) (m k) (n k) (m (k+1)) (n (k+1))

namespace Walk28
variable (P : Walk28 F c)

noncomputable def pt (A : ℝ) (k : ℕ) : ℝ × ℝ :=
  (P.t.1+((P.m k:ℝ)+P.n k)*A,P.t.2+((P.m k:ℝ)-P.n k)*F)

theorem vertical (hf : 0 < F) {k : ℕ} (hk : k < P.len) :
    (c ≤ (P.pt A k).2 ∧ (P.pt A (k+1)).2 = (P.pt A k).2-F) ∨
    ((P.pt A k).2 ≤ c ∧ (P.pt A (k+1)).2 = (P.pt A k).2+F) :=
  vertical28 hf P.inside (P.step k hk)

theorem hull (hf : 0 < F) {k : ℕ} (hk : k ≤ P.len) :
    min (P.pt A 0).2 (c-F) ≤ (P.pt A k).2 ∧
    (P.pt A k).2 ≤ max (P.pt A 0).2 (c+F) := by
  induction k with
  | zero => exact ⟨min_le_left .., le_max_left ..⟩
  | succ k ih =>
    obtain ⟨lo,hi⟩ := ih (by omega)
    rcases P.vertical (A:=A) hf hk with ⟨h,d⟩|⟨h,d⟩
    · exact ⟨min_le_of_right_le (by linarith), le_trans (by linarith : _ ≤ (P.pt A k).2) hi⟩
    · exact ⟨le_trans lo (by linarith), le_max_of_le_right (by linarith)⟩

theorem same (A : ℝ) (k : ℕ) : coset28 A F (P.pt A k) (P.pt A 0) := by
  refine ⟨P.m 0-P.m k,P.n 0-P.n k,?_,?_⟩ <;> simp only [pt] <;> push_cast <;> ring

theorem remaining {k : ℕ} (hk : k ≤ P.len) :
    |P.m k|+|P.n k|+(k:ℤ) = |P.m 0|+|P.n 0| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := ih (by omega)
    rcases P.step k hk with ⟨h,e,f,_⟩|⟨h,e,f,_⟩|⟨h,e,f,_⟩|⟨h,e,f,_⟩
    · rw [e,f,abs_of_nonneg (by omega : 0 ≤ P.m k - 1)]
      rw [abs_of_pos h] at this
      omega
    · rw [e,f,abs_of_nonpos (by omega : P.m k + 1 ≤ 0)]
      rw [abs_of_neg h] at this
      omega
    · rw [e,f,abs_of_nonneg (by omega : 0 ≤ P.n k - 1)]
      rw [abs_of_pos h] at this
      omega
    · rw [e,f,abs_of_nonpos (by omega : P.n k + 1 ≤ 0)]
      rw [abs_of_neg h] at this
      omega

theorem unique (ha : 0 < A) (hf : 0 < F) {i j : ℕ}
    (hi : i ≤ P.len) (hj : j ≤ P.len) (h : P.pt A i = P.pt A j) : i = j := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [pt, add_right_inj] at hx hy
  have x := mul_right_cancel₀ ha.ne' hx
  have y := mul_right_cancel₀ hf.ne' hy
  have x' : P.m i + P.n i = P.m j + P.n j := by exact_mod_cast x
  have y' : P.m i - P.n i = P.m j - P.n j := by exact_mod_cast y
  have rhs := P.remaining hi
  rw [show P.m i = P.m j by omega, show P.n i = P.n j by omega] at rhs
  have := P.remaining hj
  omega

end Walk28
end RegularDissection.Frame
