import RegularDissection.DirectTrace28

noncomputable section
open scoped Classical
namespace RegularDissection.Frame.Direct

def hit (m : ℕ) (a : ℤ) (b : ℂ) (j : ℤ) (x : ℂ) : ℝ :=
  if (m:ℤ) ∣ j-a ∧ x=b then 1 else 0

/-- For fixed displacement parameters every slot has a fixed label
offset and the same starting-point correction at a fixed reference. -/
theorem recover {m : ℕ} {a d : ℤ} {b : ℂ} {f : Fin m → ℂ} {i j : Fin m} {x y : ℂ}
    (p : (m:ℤ) ∣ (i.val:ℤ)+d-a ∧ x+f i=b)
    (q : (m:ℤ) ∣ (j.val:ℤ)+d-a ∧ y+f j=b) :
    (i,x)=(j,y) := by
  have z := dvd_sub p.1 q.1
  rw [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] at z
  have e : Int.ModEq (m:ℤ) (j.val:ℤ) (i.val:ℤ) := Int.modEq_iff_dvd.mpr z
  unfold Int.ModEq at e
  rw [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ j.val) (by omega),
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ i.val) (by omega)] at e
  have ij : i=j := Fin.ext (by omega)
  subst j
  rw [add_right_cancel (p.2.trans q.2.symm)]

theorem slot {m : ℕ} {D : Finset (Fin m × ℂ)} {w : Fin m × ℂ → ℝ}
    {M : ℝ} (nn : 0 ≤ M) (bound : ∀ t ∈ D, |w t| ≤ M)
    (a : ℤ) (b : ℂ) (d : ℤ) (f : Fin m → ℂ) :
    |∑ t ∈ D, w t * hit m a b (t.1.val+d) (t.2+f t.1)| ≤ M := by
  by_cases h : ∃ t ∈ D, (m:ℤ) ∣ (t.1.val:ℤ)+d-a ∧ t.2+f t.1=b
  · obtain ⟨t,ht,k⟩ := h
    rw [Finset.sum_eq_single_of_mem t ht]
    · simpa [hit,k] using bound t ht
    intro r _ ne
    have no : ¬ ((m:ℤ) ∣ (r.1.val:ℤ)+d-a ∧ r.2+f r.1=b) := fun h' => ne (recover h' k)
    simp [hit,no]
  · rw [Finset.sum_eq_zero]
    · rwa [abs_zero]
    intro r hr
    have no : ¬ ((m:ℤ) ∣ (r.1.val:ℤ)+d-a ∧ r.2+f r.1=b) := fun h' => h ⟨r,hr,h'⟩
    simp [hit,no]

end RegularDissection.Frame.Direct
