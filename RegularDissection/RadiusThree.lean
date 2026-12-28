import RegularDissection.RadiusData
import RegularDissection.PairFlat
import RegularDissection.SevenPositive

/-! One radius and one list of movements for both parities. -/
noncomputable section
open Pentagon
open OddFour (root polygon)
open scoped ComplexConjugate
namespace RegularDissection.Whole
open Seven Glide

theorem three_fits (u : Circle) : ∀ m ∈ three, Fits u m := by
  simp only [three,List.forall_mem_cons]
  exact ⟨base_eq u,once_eq u,plus_eq u,by simp⟩

theorem straight_zero (u : Circle) (o : Bool) : ∀ x ∈ extra o, signed u x = 0 := by
  cases o
  · simp only [extra,straight,Bool.false_eq_true,ite_false,List.forall_mem_cons]
    refine ⟨?_,?_,by simp⟩ <;>
      rw [signed,oriented (unit_star u)] <;> norm_num [det,first,second]
  · simp [extra]

theorem two_det {w : ℝ} : ∀ x ∈ two, 0 < det w x.1 x.2.1 x.2.2 := by
  simp only [two,two_1,two_2,List.forall_mem_append,List.forall_mem_cons]
  refine ⟨?_,⟨?_,?_,?_,?_⟩⟩ <;> norm_num [det,first,second]
  linarith

theorem three_det {w : ℝ} (hw : 1 < w) (hl : w < 2) :
    ∀ x ∈ threeParts, 0 < det w x.1 x.2.1 x.2.2 := by
  simp only [threeParts,Whole.lower,upper,outer,List.forall_mem_append,List.forall_mem_cons]
  refine ⟨⟨?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> norm_num [det,first,second] <;> linarith

variable {n d t : ℕ}

theorem altitude (hn : 3 ≤ n) : 0 < (root n).im := by
  have h := positive_wedge hn
  rw [side_cycle] at h
  simpa [side,area] using h

theorem angle (hn : 6 < n) : 1 < 2*(root n).re ∧ 2*(root n).re < 2 := by
  constructor
  · rw [← pow_one (root n),OddFour.root_re,Nat.cast_one,mul_one]
    have hn' : (6:ℝ) < n := by exact_mod_cast hn
    have ht : 2*Real.pi/n < Real.pi/3 := by
      rw [div_lt_iff₀ (by linarith : (0:ℝ) < n)]
      nlinarith [Real.pi_pos]
    have he := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ht
    rw [Real.cos_pi_div_three] at he
    linarith
  · have hh : (root n).re^2+(root n).im^2 = 1 := by rw [← Seven.step_eq]; exact unit_length _
    nlinarith [sq_pos_of_pos (altitude (by omega : 3 ≤ n))]

theorem good_template (hd : 3 ≤ d) : positive (root (2*d)) (template (oddHalf d)) := by
  have he : root (2*d)*conj (root (2*d)) = 1 := by rw [← Seven.step_eq]; exact unit_star _
  intro x hx
  rw [oriented he]
  apply mul_pos _ (altitude (by omega))
  unfold template at hx
  split at hx
  · exact two_det x hx
  · rename_i ho
    simp only [oddHalf,decide_eq_true_eq] at ho
    have hw := angle (by omega : 6 < 2*d)
    exact three_det hw.1 hw.2 x hx

/-- Change only the prototype when the parity of d changes. -/
theorem three_to_two (hd : 3 ≤ d) :
    Dissects (polygon (2*d)) (Seven.prototype (root (2*d)) (template (oddHalf d)) 6 (by decide))
      (fun i => normalized (s := 6) (by norm_num)
        (family (Seven.step (2*d)) 2 d three i)) := by
  have h := by_pairs_with_lines (d := d) (u := Seven.step (2*d))
    (Q := template (oddHalf d)) (by omega) (by decide : 0 < 6) (Seven.step_eq _)
    (by rw [Seven.step_eq]; exact good_template hd) (three_fits _)
    (straight_zero _ (oddHalf d)) (checked_radius _)
  simpa only [Nat.cast_ofNat,Seven.step_eq] using h

theorem even_polygon (hd : 3 ≤ d) : CanDissect (2*d) (3*d) :=
  (three_to_two hd).canDissect (by simp [three]; ring)

theorem two_contours (ht : 1 ≤ t) :
    Dissects (polygon (4*t+2)) (Seven.prototype (root (4*t+2)) two 6 (by decide))
      (fun i => normalized (s := 6) (by norm_num)
        (family (Seven.step (4*t+2)) 2 (2*t+1) three i)) := by
  have ho : oddHalf (2*t+1) = true := by simp only [oddHalf,decide_eq_true_eq]; omega
  simpa only [template,ho,ite_true,show 2*(2*t+1) = 4*t+2 by omega] using
    three_to_two (by omega : 3 ≤ 2*t+1)

theorem three_contours (ht : 2 ≤ t) :
    Dissects (polygon (4*t)) (Seven.prototype (root (4*t)) threeParts 6 (by decide))
      (fun i => normalized (s := 6) (by norm_num)
        (family (Seven.step (4*t)) 2 (2*t) three i)) := by
  have ho : oddHalf (2*t) = false := by simp [oddHalf]
  simpa only [template,ho,Bool.false_eq_true,ite_false,show 2*(2*t) = 4*t by omega] using
    three_to_two (by omega : 3 ≤ 2*t)

end RegularDissection.Whole
