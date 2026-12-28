import RegularDissection.OscTotal28

open MeasureTheory Finset
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m : ℕ} (R : Schedule G)
  {f : Fin m → ℂ → ℝ} {M C U L e : ℝ}

/-- The cost at a fixed physical edge, summing all reference labels. -/
def cost (f : Fin m → ℂ → ℝ) (a : ℤ) (b : ℂ) (i : ℕ) : ℝ :=
  ∑ w ∈ (R.K i).paths, (R.K i).μ w * ∑' t : Fin m × ℂ,
    |send (jump G t.1.val) (body G)
      ((R.K i).rowScale t.1.val (R.state t.1.val (f t.1) i)) w t.2 *
      G.flux (hit m a b) w.1 t.1.val t.2|

theorem price (support : ∀ j : Fin m, Kernel.available G (R.region 0) j.val (f j))
    (hm : 0 ≤ M) (bound : ∀ j x, |f j x| ≤ M)
    (hf : ∀ j, Integrable (f j)) (zero : ∀ j, (∫ x, f j x) = 0)
    (l1 : ∀ j, (∫ x, |f j x|) ≤ L)
    (small : e ≤ 0.00007)
    (rad : ∀ i, 0 < (R.K i).w ∧ (R.K i).w/G.s ≤ e*0.35^i)
    (oscill : ∀ j i, Integrable (osc (R.K i).w (f j)) ∧
      (∫ x, osc (R.K i).w (f j) x) ≤ U * 0.35^i)
    (cn : 0 ≤ C) (lim : R.budget M U L e ≤ C) (a : ℤ) (b : ℂ) :
    Summable (R.cost f a b) ∧ ∑' i, R.cost f a b i ≤ R.amount M C := by
  apply R.total hm cn
  · intro i
    exact sum_nonneg fun w _ => mul_nonneg ((R.K i).positive w)
      (tsum_nonneg fun _ => abs_nonneg _)
  intro i
  exact (R.K i).price (f:=fun j : Fin m => R.state j.val (f j) i)
    (fun j => R.covered (support j) i) (ceiling_nonneg hm cn i)
    (fun j => R.decay (support j) (bound j) (hf j) (zero j) (l1 j) small rad
      (oscill j) cn lim i) a b

end RegularDissection.Frame.Central.Schedule
