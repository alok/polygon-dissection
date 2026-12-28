import RegularDissection.DirectScript28
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram

variable (G : Diagram)

/-- The same script works whenever both endpoints plus the reserve r
lie in the small disk. This condition is invariant under path reversal. -/
def InteriorRun (P : Script) (v : ℂ) (r : ℝ) : Prop :=
  ∀ i j : ℤ, (G.p:ℤ) ∣ j-i → ∀ x : ℂ,
    ‖x‖+r ≤ 1.5*G.s → ‖x+G.rot j v‖+r ≤ 1.5*G.s →
    G.Runs i P j x (x+G.rot j v)

def diff (d : ℤ) := 1 - dir G.t d

theorem double {P : Script} {v : ℂ} {r : ℝ} (run : G.InteriorRun P v r)
    {d : ℤ} (shift : (G.p:ℤ) ∣ d) {a : ℝ} (cost : r+‖v‖ ≤ a) :
    G.InteriorRun (.thenDo P (.back (.shift d P))) (G.diff d*v) a := by
  intro i j h x hx hy
  have b : ‖x+G.rot j v‖+r ≤ 1.5*G.s := by
    linarith only [norm_add_le x (G.rot j v),G.rot_norm j v,cost,hx]
  have ok : (G.p:ℤ) ∣ j+d-i := by rw [show j+d-i=j-i+d by ring]; exact dvd_add h shift
  have t : x+G.rot j (G.diff d*v)+G.rot (j+d) v=x+G.rot j v := by
    rw [rot_shift]; unfold rot diff; ring
  rw [Runs]
  refine ⟨x+G.rot j v, run i j h x (by linarith [norm_nonneg v]) b, ?_⟩
  have z := run i (j+d) ok (x+G.rot j (G.diff d*v)) (by linarith [norm_nonneg v])
    (by rw [t]; exact b)
  rw [t] at z
  rw [Runs,Runs]
  exact z

theorem power {P : Script} {v : ℂ} (run : G.InteriorRun P v 0)
    {d : ℤ} (shift : (G.p:ℤ) ∣ d) (h : ‖G.diff d‖ ≤ 1/2) (n : ℕ) :
    ∃ Q : Script, Q.size = 2^n*P.size ∧ G.InteriorRun Q ((G.diff d)^n*v)
      (2*(1-‖G.diff d‖^n)*‖v‖) := by
  induction n with
  | zero => exact ⟨P,by simp,by simpa using run⟩
  | succ n ih =>
    obtain ⟨Q,sz,h₁⟩ := ih
    refine ⟨.thenDo Q (.back (.shift d Q)),?_,?_⟩
    · simp only [Script.size,sz,pow_succ]; ring
    · rw [pow_succ' (G.diff d),mul_assoc]
      apply G.double h₁ shift
      rw [norm_mul,norm_pow,pow_succ]
      have k := mul_le_mul_of_nonneg_left h (mul_nonneg
        (pow_nonneg (norm_nonneg (G.diff d)) n) (norm_nonneg v))
      linarith only [k]

end RegularDissection.Frame.Direct.Diagram
