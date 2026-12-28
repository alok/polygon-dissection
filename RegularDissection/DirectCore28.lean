import RegularDissection.DirectSeed28
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

/-- Only a radius controlled by u is needed even for the first quad. -/
theorem core (fine : G.err ≤ G.s/100) {u : ℂ} (hu : ‖u‖ ≤ 1.02*‖G.z‖)
    (room : ∀ i y, ‖y‖ ≤ ‖u‖/1.92 + 1.6*G.s → y ∈ G.S i) :
    G.Initial u := by
  have t := G.hs.trans_le G.len
  obtain ⟨B,U,b,v,l,e⟩ := ideal_scaled t hu
  refine G.seed fine b v (by rw [norm_neg,v]) e (by linarith) ?_ ?_
  · intro i y h
    have c : ‖B*(1-U)‖ ≤ ‖u‖/1.92 := by
      have o := congrArg (fun w : ℂ => ‖w‖) e
      change ‖B*(1-U)*(1- -U)‖ = ‖u‖ at o
      rw [norm_mul,sub_neg_eq_add] at o
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<1.92)]
      exact (mul_le_mul_of_nonneg_left l (norm_nonneg _)).trans_eq o
    exact room i y (by linarith only [c,(abs_le.mp h).2])
  · intro i y h
    have k : B-u=B*U^2 := by rw [← e]; unfold offset;ring
    rw [k,norm_mul,b,norm_pow,v,one_pow,mul_one] at h
    exact G.ring i y ((abs_sub_le _ ‖G.z‖ _).trans (by linarith only [h,G.centre,G.hs]))

theorem micro (fine : G.err ≤ G.s/100) {w : ℂ} (hw : ‖w‖ ≤ G.s/50) :
    G.Initial w := by
  apply G.core fine (by linarith [G.len,G.hs])
  intro i y h
  have q : ‖w‖/1.92 ≤ G.s/50 := (div_le_iff₀ (by norm_num : (0:ℝ)<1.92)).mpr (by linarith [G.hs])
  exact G.disk i y (by linarith only [h,q,G.hs])

end RegularDissection.Frame.Direct.Diagram
