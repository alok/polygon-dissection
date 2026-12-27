import RegularDissection.HookArms

noncomputable section
namespace RegularDissection.Hex

def first (s : ℤ) (c : Code) :=
  ((s ≤ c.2.1 ∧ c.2.1 < s+2) ∧ -s ≤ c.2.2 ∧ c.2.2 ≤ 0) ∨
  (c.2.1 = s+2 ∧ -s-3 ≤ c.1 ∧ c.1 < -2)

def second (s : ℤ) (c : Code) :=
  ((-s-3 ≤ c.2.2 ∧ c.2.2 < -s-1) ∧ 1 ≤ c.2.1 ∧ c.2.1 ≤ s+2) ∨
  (c.2.2 = -s-1 ∧ -2 ≤ c.1 ∧ c.1 < s)

def sector (s : ℤ) (c : Code) := first s c ∨ second s c

theorem along (n : ℕ) (P : Prop) (x : ℤ) :
    (∑ i ∈ Finset.range n, bit (P ∧ (i:ℤ) = x)) = bit (P ∧ 0 ≤ x ∧ x < n) := by
  induction n with
  | zero =>
    have h : ¬ (P ∧ 0 ≤ x ∧ x < (↑(0:ℕ):ℤ)) := by omega
    simp only [Finset.range_zero,Finset.sum_empty,bit,ite_eq_right h]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    symm
    apply split_bit
    · by_cases hp : P
      · simp only [hp,true_and]; omega
      simp [hp]
    rintro ⟨⟨_,_,hx⟩,_,ex⟩
    omega

theorem first_row (s : ℕ) : Copies (s+1) (fun c => bit (first s c)) := by
  convert Copies.range (s+1) (one_first s) using 1
  funext c
  simp only [Finset.sum_apply,firstArm,Finset.sum_add_distrib,along]
  apply split_bit
  · unfold first; omega
  omega

theorem second_row (s : ℕ) : Copies (s+2) (fun c => bit (second s c)) := by
  convert Copies.range (s+2) (one_second s) using 1
  funext c
  simp only [Finset.sum_apply,secondArm,Finset.sum_add_distrib,along]
  apply split_bit
  · unfold second; omega
  omega

theorem Copies.congr {s : ℕ} {u v : Code → ℕ} (h : Copies s u)
    (he : ∀ c, valid c = true → u c = v c) : Copies s v := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf,fun c hc => (h c hc).trans (he c hc)⟩

theorem sector_rows (s : ℕ) : Copies (2*s+3) (fun c => bit (sector s c)) := by
  rw [show 2*s+3 = (s+1)+(s+2) by omega]
  apply ((first_row s).add (second_row s)).congr
  intro c hc
  have hv := of_decide_eq_true hc
  rw [Pi.add_apply]
  symm
  apply split_bit
  · rfl
  unfold first second
  omega

end RegularDissection.Hex
