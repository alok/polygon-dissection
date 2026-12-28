import RegularDissection.TinyPair28
import RegularDissection.TinyMesh28

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

theorem at_ring (j : ℤ) {x : ℂ} (b : ‖x‖ ≤ 1.5*G.s) :
    |‖x+ray G.z G.t j‖-G.C| ≤ 3*G.s := by
  have r := abs_norm_sub_norm_le (x+ray G.z G.t j) (ray G.z G.t j)
  rw [add_sub_cancel_right,show ‖ray G.z G.t j‖ = ‖G.z‖ by
    rw [ray,norm_mul,show ‖dir G.t j‖ = 1 from unit _,mul_one]] at r
  exact (abs_sub_le _ ‖G.z‖ _).trans (by linarith only [r,b,G.centre,G.hs])

/-- For two adjacent pairs, only the first displacement must be short
if both endpoints are controlled. The fourth step is read backwards. -/
theorem quad_inside {e f g l : ℤ} (labels : sameLayers G.p G.q 0 e f g l)
    {u v : ℂ} (h₁ : ray G.z G.t e-ray G.z G.t f=u)
    (h₂ : ray G.z G.t l-ray G.z G.t g=v) (small : ‖u‖ ≤ G.s/2) :
    G.InteriorRun (.quad e f g l) (u-v) 0 := by
  intro i j ij x bx by'
  let y := x+G.rot j (u-v)
  let m := x+G.rot j u
  have ne : ‖x‖ ≤ 1.5*G.s := by linarith
  have nl : ‖y‖ ≤ 1.5*G.s := by unfold y;linarith
  have nx : ‖x‖ ≤ 2*G.s := by linarith [G.hs]
  have ny : ‖y‖ ≤ 2*G.s := by linarith [G.hs]
  have nm : ‖m‖ ≤ 2*G.s := by
    unfold m
    linarith only [norm_add_le x (G.rot j u),G.rot_norm j u,small,ne]
  have a := G.at_ring (j+e) ne
  have b := G.at_ring (j+l) nl
  rw [Runs]
  refine ⟨G.layers labels ij,x+ray G.z G.t (j+e),m,y+ray G.z G.t (j+l),
    ⟨G.disk _ _ nx,G.ring _ _ a,rfl⟩,⟨G.disk _ _ nm,G.ring _ _ a,?_⟩,
    ⟨G.disk _ _ nm,G.ring _ _ b,?_⟩,⟨G.disk _ _ ny,G.ring _ _ b,rfl⟩⟩
  · unfold m
    rw [← h₁,rot_sub,rot_ray,rot_ray]
    abel
  · unfold y m
    rw [rot_sub,← h₂,rot_sub,rot_ray,rot_ray]
    abel

theorem width_eq (a r : ℤ) :
    ray G.z G.t (G.p*a)-ray G.z G.t (G.p*a+G.q*r)=G.width r*dir G.step a := by
  have h : dir G.t (G.p*a) = dir G.step a := by simpa [dir,turn,step] using translate G.t 0 G.p a
  rw [ray,ray,translate,h,width]
  ring

theorem tiny {r : ℤ} (l : 0 < ‖G.width r‖) (small : ‖G.width r‖ ≤ G.s/2)
    {u : ℂ} (hu : ‖u‖ ≤ 2*‖G.width r‖) :
    ∃ (P : Script) (v : ℂ), P.size=1 ∧ ‖v-u‖ ≤ ‖G.width r‖*G.step ∧
      ‖v‖ ≤ 2*‖G.width r‖ ∧ G.InteriorRun P v 0 := by
  obtain ⟨a,c,t,b⟩ := same_mesh rfl l G.mesh.1 hu
  let e : ℤ := G.p*a
  let j : ℤ := G.p*c
  have lay : sameLayers G.p G.q 0 e (e+G.q*r) (j+G.q*r) j :=
    ⟨⟨a,by simp [e]⟩,⟨r,by ring⟩,⟨c-a,by dsimp [e,j];ring⟩,⟨-r,by ring⟩,⟨c,by simp [j]⟩⟩
  refine ⟨_,_,rfl,t,b,G.quad_inside lay (G.width_eq a r) (G.width_eq c r) ?_⟩
  rw [norm_mul,show ‖dir (G.p*G.t) a‖=1 from unit _,mul_one]
  exact small

end RegularDissection.Frame.Direct.Diagram
