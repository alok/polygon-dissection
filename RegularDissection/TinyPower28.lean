import RegularDissection.TinyRun28

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

/-- Corrections need only one target difference. To power them, shift
each source edge by one step p, independently of the annular thickness. -/
theorem lift_tiny (fine : G.err ≤ G.s/104) {r : ℤ} (l : 0 < ‖G.width r‖)
    (small : 2*‖G.width r‖ < 3*G.err) (n : ℕ)
    {w : ℂ} (hw : ‖w‖ ≤ 2*‖G.width r‖) :
    ∃ (Q : Script) (v : ℂ), Q.size = 2^n ∧ ‖v-w‖ ≤ ‖G.width r‖*G.step ∧
      ∀ i j : ℤ, (G.p:ℤ) ∣ j-i → ∀ x : ℂ, ‖x‖ ≤ 1.2*G.s →
        G.Runs i Q j x (x+G.rot j ((G.diff G.p)^n*v)) := by
  obtain ⟨_,_,upper,h⟩ := G.single_step fine
  obtain ⟨P,v,sz,ev,hv,run⟩ := G.tiny l (by linarith) hw
  obtain ⟨Q,qsz,body⟩ := G.power run (dvd_refl (G.p:ℤ)) (by linarith) n
  refine ⟨Q,v,by rw [qsz,sz,mul_one],ev,?_⟩
  intro i j h₀ x hx
  have a : ‖(G.diff G.p)^n*v‖ ≤ ‖v‖ := by
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (by linarith))
  have b : 2*(1-‖G.diff G.p‖^n)*‖v‖ ≤ 2*‖v‖ := by
    linarith only [mul_nonneg (pow_nonneg (norm_nonneg (G.diff G.p)) n) (norm_nonneg v)]
  apply body i j h₀ x
  · linarith only [b,hv,small,hx,fine,G.hs]
  · linarith only [norm_add_le x (G.rot j ((G.diff G.p)^n*v)),
      G.rot_norm j ((G.diff G.p)^n*v),a,hv,hx,b,small,fine,G.hs]

end RegularDissection.Frame.Direct.Diagram
