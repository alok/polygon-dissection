import RegularDissection.StrictOperations28

open MeasureTheory
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct
variable {w : ℂ → ℝ} (m : ℕ) (a : ℤ)

theorem read_point (hw : AlmostContinuous w) (j : ℤ) (d : ℂ) :
    ∃ g : ℂ → ℝ, AlmostContinuous g ∧
      ∀ b, HasSum (fun x => w x * hit m a b j (x+d)) (g b) := by
  by_cases h : (m:ℤ) ∣ j-a
  · refine ⟨fun b => w (b-d),by simpa only [sub_eq_add_neg] using hw.shift (-d),?_⟩
    intro b
    have e : (fun x => w x * hit m a b j (x+d)) =
        fun x => if x=b-d then w (b-d) else 0 := by
      funext x
      simp only [hit,h,true_and,← eq_sub_iff_add_eq]
      split
      · subst x; rw [mul_one]
      · rw [mul_zero]
    rw [e]
    exact hasSum_ite_eq _ _
  · refine ⟨_,AlmostContinuous.const 0,?_⟩
    intro b
    simp only [hit,h,false_and,ite_false,mul_zero]
    exact hasSum_zero

/-- At a fixed edge label, the sum over all physical starting points
    simply reads finitely many translates of w with signs. -/
theorem read_script (hw : AlmostContinuous w) (G : Diagram) (P : Script) (j : ℤ) (d : ℂ) :
    ∃ g : ℂ → ℝ, AlmostContinuous g ∧
      ∀ b, HasSum (fun x => w x * G.flux (hit m a b) P j (x+d)) (g b) := by
  induction P generalizing j d with
  | empty =>
    refine ⟨_,AlmostContinuous.const 0,?_⟩
    intro b
    simp only [Diagram.flux,mul_zero]
    exact hasSum_zero
  | quad e f g l =>
    obtain ⟨_,ae,re⟩ := read_point m a hw (j+e) d
    obtain ⟨_,af,rf⟩ := read_point m a hw (j+f) (d+G.delta j e f)
    obtain ⟨_,ag,rg⟩ := read_point m a hw (j+g) (d+G.delta j e f)
    obtain ⟨_,al,rl⟩ := read_point m a hw (j+l) (d+(G.delta j e f+G.delta j g l))
    refine ⟨_,(((ae.sub af).add ag).sub al),?_⟩
    intro b
    simp only [Diagram.flux,mul_sub,mul_add,add_assoc]
    exact (((re b).sub (rf b)).add (rg b)).sub (rl b)
  | back P ih =>
    obtain ⟨_,ap,rp⟩ := ih j (d-G.net P j)
    refine ⟨_,(AlmostContinuous.const 0).sub ap,?_⟩
    intro b
    simp only [Diagram.flux,mul_neg,zero_sub,add_sub_assoc]
    exact (rp b).neg
  | thenDo P Q ih jk =>
    obtain ⟨_,ap,rp⟩ := ih j d
    obtain ⟨_,aq,rq⟩ := jk j (d+G.net P j)
    refine ⟨_,ap.add aq,?_⟩
    intro b
    simp only [Diagram.flux,mul_add,add_assoc]
    exact (rp b).add (rq b)
  | shift k P ih => exact ih (j+k) d

end RegularDissection.Frame.Central
