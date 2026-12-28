import RegularDissection.OscResult28
import RegularDissection.DirectAbsolute28

open MeasureTheory Finset
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m : ℕ} {R : Schedule G} {f : Fin m → ℂ → ℝ} {P : ℝ}

def entry (R : Schedule G) (f : Fin m → ℂ → ℝ) (i : ℕ)
    (w : Script × ℂ) (u : ℤ → ℂ → ℝ) (t : Fin m × ℂ) :=
  send (jump G t.1.val) (body G) ((R.K i).rowScale t.1.val
    (R.state t.1.val (f t.1) i)) w t.2 * G.flux u w.1 t.1.val t.2

def row (R : Schedule G) (f : Fin m → ℂ → ℝ) (u : ℤ → ℂ → ℝ) (i : ℕ) :=
  ∑ j : Fin m, R.testFlow j.val (f j) u i

theorem Routed.finite (h : R.Routed f P) (i : ℕ) (w : Script × ℂ) (a : ℤ) (b : ℂ) :
    Summable (R.entry f i w (hit m a b)) := by
  obtain ⟨M,C,lim⟩ := h.bound
  refine (G.absolute (w:=fun t : Fin m × ℂ => send (jump G t.1.val) (body G)
    ((R.K i).rowScale t.1.val (R.state t.1.val (f t.1) i)) w t.2)
    (M:=10000/9801*|ceiling G M C i|) (by positivity) ?_ a b w.1).1
  intro t
  unfold send
  split
  · exact (tighter ((R.K i).capacity (R.covered (h.available t.1) i) t.2)).trans
      (mul_le_mul_of_nonneg_left ((lim _ i _).trans (le_abs_self _)) (by norm_num))
  · rw [abs_zero]; positivity

theorem Routed.major (h : R.Routed f P) (a : ℤ) (b : ℂ) (i : ℕ) :
    |R.row f (hit m a b) i| ≤ R.cost f a b i := by
  unfold row testFlow
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  rw [← mul_sum,abs_mul,abs_of_nonneg ((R.K i).positive w)]
  apply mul_le_mul_of_nonneg_left _ ((R.K i).positive w)
  have s := h.finite i w a b
  have t := norm_tsum_le_tsum_norm s.norm
  rw [s.tsum_prod,tsum_fintype] at t
  simp only [Real.norm_eq_abs] at t
  exact t

/-- One correction on the actual edge, summing every reference
    before passing to the limit in the round number. -/
def correction (R : Schedule G) (f : Fin m → ℂ → ℝ) (a : ℤ) (b : ℂ) :=
  ∑' i, R.row f (hit m a b) i

theorem Routed.absolute (h : R.Routed f P) (a : ℤ) (b : ℂ) :
    Summable (R.row f (hit m a b)) ∧ |R.correction f a b| ≤ P := by
  obtain ⟨s,l⟩ := h.price a b
  have u := Summable.of_norm_bounded s (f:=R.row f (hit m a b))
    (fun i => by rw [Real.norm_eq_abs]; exact h.major a b i)
  refine ⟨u,?_⟩
  have v := norm_tsum_le_tsum_norm u.norm
  rw [Real.norm_eq_abs] at v
  exact v.trans ((u.norm.tsum_le_tsum (fun i => by
    rw [Real.norm_eq_abs]; exact h.major a b i) s).trans l)

end RegularDissection.Frame.Central.Schedule
