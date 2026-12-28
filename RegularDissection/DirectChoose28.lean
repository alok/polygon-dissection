import RegularDissection.DirectRound28
import RegularDissection.DirectEstimate28

noncomputable section
namespace RegularDissection.Frame.Direct

/-- Two independent angular meshes. h is the source spacing and k the
target spacing. The errors are expressed in physical lengths. -/
theorem choose {z u : ℂ} {T h k : ℝ} (hz : ‖z‖ = T)
    (ht : 1 ≤ T) (hu : ‖u‖ ≤ 1.02) (hh : 0 < h) (hk : 0 < k) :
    ∃ j r s : ℤ,
      let A := z*dir h j
      let V := dir k r
      let W := dir h s
      ‖W+V‖ ≤ h/2 ∧ ‖offset A V W-u‖ ≤ T*(2*h+k) ∧
      ‖A*(1-V)‖ ≤ ‖u‖/1.92+T*(k/2) := by
  obtain ⟨B,U,b,v,long,e⟩ := ideal ht hu
  obtain ⟨j,a⟩ := round z B (b.trans hz.symm) hh
  obtain ⟨r,y⟩ := round 1 U (by rw [v,norm_one]) hk
  rw [one_mul,norm_one,one_mul] at y
  let V := dir k r
  have nv : ‖V‖=1 := unit _
  obtain ⟨s,w⟩ := round 1 (-V) (by rw [norm_neg,nv,norm_one]) hh
  rw [one_mul,sub_neg_eq_add,norm_one,one_mul] at w
  have a' : ‖z*dir h j‖=T := by rw [norm_mul,hz,show ‖dir h j‖=1 from unit _,mul_one]
  rw [hz] at a
  have p := estimate (by linarith : 0 ≤ T) a' b nv v a y w
  have q := between (by linarith : 0 ≤ T) a' b long y
  rw [e] at p q
  exact ⟨j,r,s,w,p,q⟩

end RegularDissection.Frame.Direct
