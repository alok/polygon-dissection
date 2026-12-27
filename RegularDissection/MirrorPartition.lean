import RegularDissection.MirrorShape

/-! An oblique square with two opposite corners removed. The lengths of
the two end zones can vary without changing the family of motions. -/
noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.MirrorRows

def zone (l r m x y : ℝ) :=
  (l ≤ x ∧ x ≤ r) ∧ (l ≤ y ∧ y ≤ r) ∧ x-y ≤ m ∧ y-x ≤ m

theorem ordered {l r x y : ℝ} {m : ℕ} (hl : l ≤ 0) (hr : (m:ℝ) ≤ r)
    (hm : 0 < (m:ℝ)) (hs : y < x) (h : Int.fract x ≠ Int.fract y) :
    portion l r m m x y + portion l r m m y x = bit (zone l r m x y) := by
  have ha : x-y ≠ (m:ℝ) := by
    intro he
    have ht : x = y + m := by linarith
    exact h (by rw [ht,Int.fract_add_natCast])
  have hb : ¬ (0 ≤ y-x) := by linarith
  have hc : ¬ (x - (y-m) < m) := by linarith
  simp only [portion,row,lower,upper,middle,id_eq,sub_zero,hb,hc,false_and,and_false]
  by_cases hd : x-y < m
  · by_cases hy : y < 0
    · have hx : x < m := by linarith
      simp only [hy,not_le.mpr hy,hx,not_le.mpr hx,and_true,false_and,and_false,
        hd,sub_nonneg.mpr hs.le,bit,zone]
      split_ifs <;> grind
    have hy' := le_of_not_gt hy
    by_cases hx : (m:ℝ) ≤ x
    · have ht : 0 ≤ y-(x-m) := by linarith
      have hu : y-(x-m) < m := by linarith
      simp only [hy,hx,not_lt.mpr hx,ht,hu,true_and,and_true,false_and,and_false,bit,zone]
      split_ifs <;> grind
    have hx' := not_le.mp hx
    have hy₁ : y < (m:ℝ) := hs.trans hx'
    have hx₀ := hy'.trans hs.le
    have hz : zone l r m x y := by unfold zone; grind
    simp only [hy,hx,hy',hx₀,hx',hy₁,hz,true_and,and_true,
      false_and,and_false,bit]
    rcases lt_or_gt_of_ne h with h'|h' <;> simp [h',h'.not_gt]
  have ht : (m:ℝ) < x-y := lt_of_le_of_ne (not_lt.mp hd) (Ne.symm ha)
  have hg : ¬ 0 ≤ y-(x-m) := by linarith
  have hz : ¬zone l r m x y := by unfold zone; grind
  simp only [hd,hg,hz,false_and,and_false,bit]
  split_ifs <;> grind

theorem partition {l r : ℝ} {m : ℕ} (hl : l ≤ 0) (hr : (m:ℝ) ≤ r) (hm : 0 < m)
    {x y : ℝ} (h : Int.fract x ≠ Int.fract y) :
    portion l r m m x y + portion l r m m y x = bit (zone l r m x y) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rcases lt_or_gt_of_ne (ne_of_apply_ne Int.fract h) with ht|ht
  · rw [add_comm,ordered hl hr hp ht h.symm]
    have hs : zone l r m y x ↔ zone l r m x y := by unfold zone; tauto
    rw [hs]
  exact ordered hl hr hp ht h

end RegularDissection.MirrorRows
