import RegularDissection.StripSides28

open Finset
open scoped Classical
namespace RegularDissection.Frame

variable {A F : ℝ}

theorem multiple28 {i : ℤ} {a : ℝ} (ha : 0 < a) (hi : |(i:ℝ)*a| < a) : i = 0 := by
  rw [abs_mul,abs_of_pos ha] at hi
  have : |(i:ℝ)| < 1 := (mul_lt_mul_iff_of_pos_right ha).mp (by rwa [one_mul])
  have ht : |i| < 1 := by exact_mod_cast this
  rw [abs_lt] at ht
  omega

def coset28 (A F : ℝ) (e p : ℝ × ℝ) : Prop :=
  ∃ m n : ℤ, p.1 = e.1 + ((m:ℝ)+n)*A ∧ p.2 = e.2 + ((m:ℝ)-n)*F

/-- The two integral coordinates determine each other modulo two. -/
theorem spacing28 {e p q : ℝ × ℝ} (ha : 0 < A) (hf : 0 < F)
    (hp : coset28 A F e p) (hq : coset28 A F e q) :
    (p.1 ≠ q.1 → A ≤ |p.1-q.1|) ∧
    (p.1 = q.1 → p ≠ q → 2*F ≤ |p.2-q.2|) := by
  obtain ⟨m,n,hm,hn⟩ := hp
  obtain ⟨u,w,hu,hw⟩ := hq
  have hx : p.1-q.1 = ((↑(m+n-(u+w)):ℝ))*A := by rw [hm,hu]; push_cast; ring
  have hz (h : |p.1-q.1| < A) : m+n-(u+w)=0 := multiple28 ha (hx ▸ h)
  constructor
  · intro ne
    by_contra! h
    rw [hz h, Int.cast_zero, zero_mul] at hx
    exact ne (sub_eq_zero.mp hx)
  intro he ne
  have eq := hz (by rw [he,sub_self,abs_zero]; exact ha)
  have heq : (m:ℝ)+n-(u+w)=0 := by exact_mod_cast eq
  have hy : p.2-q.2 = (↑(m-u):ℝ)*(2*F) := by
    rw [hn,hw]
    push_cast
    linarith only [congrArg (fun x : ℝ => x * F) heq]
  by_contra! h
  have hu' := multiple28 (show 0 < 2*F by linarith) (hy ▸ h : |(↑(m-u):ℝ)*(2*F)| < 2*F)
  rw [hu',Int.cast_zero,zero_mul] at hy
  exact ne (Prod.ext he (sub_eq_zero.mp hy))

noncomputable def centre28 (F : ℝ) (l : ℤ) : ℝ := l*(2*F)

theorem centres28 {ι : Type*} {l : ι → ℤ} (hf : 0 < F)
    (hl : Function.Injective l) (i j : ι) (h : i ≠ j) :
    2*F ≤ |centre28 F (l i) - centre28 F (l j)| := by
  by_contra! hh
  unfold centre28 at hh
  rw [← sub_mul, ← Int.cast_sub] at hh
  exact h (hl (sub_eq_zero.mp (multiple28 (by linarith) hh)))

/-- Sharpness at the closed endpoints of the single-endpoint test. -/
theorem exactly_two28 (hf : 0 < F) (l : ℤ) :
    |centre28 F l - F| ≤ F ↔ l = 0 ∨ l = 1 := by
  have e : centre28 F l - F = (↑(2*l-1):ℝ) * F := by unfold centre28; push_cast; ring
  rw [e, abs_mul, abs_of_pos hf]
  constructor
  · intro h
    have ht : |(↑(2*l-1):ℝ)| ≤ 1 :=
      (mul_le_mul_iff_of_pos_right hf).mp (by rwa [one_mul])
    have hh : |2*l-1| ≤ 1 := by exact_mod_cast ht
    rw [abs_le] at hh
    omega
  · rintro (rfl|rfl) <;> norm_num

end RegularDissection.Frame
