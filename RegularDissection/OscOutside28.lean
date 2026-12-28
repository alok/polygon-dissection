import RegularDissection.OscResidue28
open Finset
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m : ℕ} {R : Schedule G} {f : Fin m → ℂ → ℝ} {P : ℝ}

/-- No weight off the legal graph. The target layer only needs period m,
    the total number of directions. -/
theorem Routed.off (h : R.Routed f P) (hp : G.p ∣ m)
    (ht : (m:ℝ)*G.t=2*Real.pi)
    (per : ∀ i j : ℤ, (m:ℤ) ∣ j-i → G.B j=G.B i)
    (a : ℤ) (b : ℂ) (bad : ¬G.edge a b (b+ray G.z G.t a)) :
    R.correction f a b = 0 := by
  have v (j : ℤ) (x y : ℂ) (g : G.edge j x y) : hit m a b j x = 0 := by
    unfold hit
    split
    · rename_i e
      obtain ⟨d,rfl⟩ := e
      apply False.elim
      apply bad
      obtain ⟨s,t,rfl⟩ := g
      rw [G.period a j (dvd_trans (by exact_mod_cast hp : (G.p:ℤ) ∣ m) d)] at s
      rw [per _ _ d,circle_period ht _ _ d] at t
      exact ⟨s,t,rfl⟩
    · rfl
  have clear {ι : Type} {u : ι → ℝ} (e : ∀ i, u i = 0) : ∑' i, u i = 0 := by
    rw [show u = (fun _ => 0) from funext e]
    simp
  unfold correction
  apply clear
  intro i
  refine sum_eq_zero fun j _ => sum_eq_zero fun w hw => ?_
  refine mul_eq_zero.mpr (.inr ?_)
  apply clear
  intro x
  refine mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hn => ?_)
  exact G.supported v (legal G (fun _ k => fits G k) (show (G.p:ℤ) ∣
    (j.val:ℤ)-j.val by simp) ((R.K i).actual w hw).2
    (R.valid (h.valid j) i) _ _ x hn)

end RegularDissection.Frame.Central.Schedule
