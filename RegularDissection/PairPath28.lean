import RegularDissection.PairSix28

/- Exact declaration bodies extracted from GridRCrossing, GridRPath and GridRSegment.
   Only the enclosing namespace and imports differ. -/
open Finset
noncomputable section
namespace RegularDissection.Frame.Path28

def cell (x d t : ℝ) (i : ℕ) := |x+t*d-i| ≤ 1/2

theorem interval {x d t : ℝ} {i : ℕ} (hx : |x| ≤ 1/2) (ht : 0 ≤ t)
    (h : cell x d t i) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ (i=0 → s=0) ∧
    (0 < i → cell x d s (i-1)) ∧ ∀ u : ℝ, s ≤ u → u ≤ t → cell x d u i := by
  rw [abs_le] at hx
  rw [cell,abs_le] at h
  by_cases hi : i=0
  · subst i
    simp only [Nat.cast_zero,sub_zero] at h
    refine ⟨0,le_rfl,ht,fun _ => rfl,by omega,?_⟩
    intro u hu hu'
    rw [cell,Nat.cast_zero,sub_zero,abs_le]
    rcases le_total 0 d with hd|hd
    · constructor <;> linarith [mul_nonneg hu hd,mul_le_mul_of_nonneg_right hu' hd]
    · constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos hu hd,mul_le_mul_of_nonpos_right hu' hd]
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have h0 : 0 ≤ (i:ℝ)-1/2-x := by linarith
  obtain ⟨s,hs,hs',he⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ s*d = (i:ℝ)-1/2-x := by
    by_cases hd : 0 < d
    · exact ⟨_,div_nonneg h0 hd.le,(div_le_iff₀ hd).mpr (by linarith),div_mul_cancel₀ _ hd.ne'⟩
    · exact ⟨0,le_rfl,ht,by linarith [mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hd)]⟩
  refine ⟨s,hs,hs',fun h => False.elim (hi h),?_,?_⟩
  · intro hi₁
    rw [cell,Nat.cast_sub hi₁,Nat.cast_one,abs_le]
    constructor <;> linarith
  · intro u hu hu'
    rw [cell,abs_le]
    rcases le_total 0 d with hd|hd
    · constructor <;> linarith [mul_le_mul_of_nonneg_right hu hd,mul_le_mul_of_nonneg_right hu' hd]
    · constructor <;> linarith [mul_le_mul_of_nonpos_right hu hd,mul_le_mul_of_nonpos_right hu' hd]

def meets (x y d e : ℝ) (i j : ℕ) :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ cell x d t i ∧ cell y e t j

theorem previous {x y d e : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    {i j : ℕ} (hm : meets x y d e i j) (hn : i+j ≠ 0) :
    (0 < i ∧ meets x y d e (i-1) j) ∨ (0 < j ∧ meets x y d e i (j-1)) := by
  obtain ⟨t,ht,ht',hi,hj⟩ := hm
  obtain ⟨u,hu,hu',hu0,hu₁,hu₂⟩ := interval hx ht hi
  obtain ⟨v,hv,hv',hv0,hv₁,hv₂⟩ := interval hy ht hj
  by_cases h : 0 < i ∧ v ≤ u
  · exact Or.inl ⟨h.1,u,hu,hu'.trans ht',hu₁ h.1,hv₂ u h.2 hu'⟩
  have hj' : 0 < j := by
    by_contra! hneg
    have h0 : j=0 := by omega
    exact h ⟨by omega, by rw [hv0 h0]; exact hu⟩
  have huv : u ≤ v := by
    by_cases hi' : i=0
    · rw [hu0 hi']; exact hv
    · exact le_of_not_ge (fun h' => h ⟨by omega,h'⟩)
  exact Or.inr ⟨hj',v,hv,hv'.trans ht',hu₂ v huv hv',hv₁ hj'⟩

def follows (A B : ℂ) (P : ℂ → Prop) (x y : ℂ) (n : ℕ) :=
  ∃ f : ℕ → ℂ, f 0 = x ∧ f n = y ∧ (∀ k, P (f k)) ∧
    (∀ k < n, f (k+1)-f k=A ∨ f (k+1)-f k=B) ∧ (∀ k, n ≤ k → f k=y)

theorem append {A B : ℂ} {P : ℂ → Prop} {x y z : ℂ} {n : ℕ}
    (h : follows A B P x y n) (hz : P z) (he : z-y=A ∨ z-y=B) :
    follows A B P x z (n+1) := by
  obtain ⟨f,hf,hf',hp,hs,_⟩ := h
  let g (k : ℕ) := if k≤n then f k else z
  refine ⟨g,by simp [g,hf],by simp [g],?_,?_,fun k hk => ite_eq_right (by omega)⟩
  · intro k
    unfold g
    split
    · exact hp _
    · exact hz
  · intro k hk
    by_cases ht : k<n
    · simpa only [g,ite_eq_left ht.le,ite_eq_left (show k+1 ≤ n from ht)] using hs k ht
    · have : k=n := by omega
      subst k
      simpa [g,hf'] using he

def atStep (z A B : ℂ) (i j : ℕ) := z-(i:ℂ)*A-(j:ℂ)*B

theorem through {x y d e : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (z A B : ℂ) (P : ℂ → Prop)
    (h : ∀ i j, meets x y d e i j → P (atStep z A B i j)) (n : ℕ) :
    ∀ i j : ℕ, i+j=n → meets x y d e i j →
      follows (-A) (-B) P z (atStep z A B i j) n := by
  induction n with
  | zero =>
    intro i j hn hm
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    subst i j
    exact ⟨fun _ => z,rfl,by simp [atStep],fun _ => by simpa [atStep] using h 0 0 hm,
      by omega,fun _ _ => by simp [atStep]⟩
  | succ n ih =>
    intro i j hn hm
    rcases previous hx hy hm (by omega) with ⟨hi,ht⟩|⟨hj,ht⟩
    · apply append (ih (i-1) j (by omega) ht) (h i j hm)
      left
      rw [atStep,atStep,Nat.cast_sub hi,Nat.cast_one]
      ring
    · apply append (ih i (j-1) (by omega) ht) (h i j hm)
      right
      rw [atStep,atStep,Nat.cast_sub hj,Nat.cast_one]
      ring

theorem two_axes {A B : ℂ} {R u v : ℝ} (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ R)
    (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2) :
    ‖(u:ℂ)*A+(v:ℂ)*B‖ ≤ R := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul hu hA (norm_nonneg _) (by norm_num))
    (mul_le_mul hv hB (norm_nonneg _) (by norm_num))).trans (by linarith)

end RegularDissection.Frame.Path28
