import RegularDissection.DirectLabel28
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram

variable (G : Diagram)

def Initial (u : ℂ) : Prop :=
  ∃ (P : Script) (v : ℂ), P.size = 1 ∧ ‖v-u‖ ≤ G.err ∧
    ∀ i j : ℤ, (G.p:ℤ) ∣ j-i → ∀ x ∈ G.S i, ‖x+G.rot j u‖ ≤ 1.55*G.s →
      G.Runs i P j x (x+G.rot j v)

theorem radial (j : ℤ) (x y : ℂ) : |‖x+G.rot j y‖-‖y‖| ≤ ‖x‖ := by
  have t := abs_norm_sub_norm_le (x+G.rot j y) (G.rot j y)
  rwa [add_sub_cancel_right,rot_norm] at t

/-- The two margins can refer to entirely different annuli. The final
target always uses the common ring, and the final source the small disk. -/
theorem seed (fine : G.err ≤ G.s/100) {u B U Z : ℂ}
    (b : ‖B‖=‖G.z‖) (v₀ : ‖U‖=1) (z : ‖Z‖=1)
    (eu : offset B U Z=u) (short : ‖u‖ ≤ 2*‖G.z‖)
    (middle : ∀ j y, |‖y‖-‖B*(1-U)‖| ≤ 1.6*G.s → y ∈ G.S j)
    (first : ∀ j y, |‖y‖-‖B-u‖| ≤ 1.6*G.s → y ∈ G.B j) :
    G.Initial u := by
  obtain ⟨e,f,g,l,eq,fw⟩ := G.labels b v₀ z (eu.symm ▸ short)
  rw [eu] at fw
  let v := ray G.z G.t
  let m := v e-v f
  let w := m+v g-v l
  have ew : ‖w-u‖ ≤ G.err := fw.1
  have eb : ‖v e-B‖ ≤ G.err := fw.2.1
  have em : |‖m-w‖-‖B*(1-U)‖| ≤ G.err := fw.2.2
  refine ⟨.quad e f g l,w,rfl,ew,?_⟩
  intro i j ok x hx h
  let Y := x+G.rot j w
  let M := x+G.rot j m
  let A := x+G.rot j (v e)
  let D := Y+G.rot j (v l)
  have hy : ‖Y‖ ≤ 1.56*G.s := by
    have t := norm_add_le (x+G.rot j u) (G.rot j (w-u))
    rw [G.rot_norm,G.rot_sub,show x+G.rot j u+(G.rot j w-G.rot j u)=Y by unfold Y;abel] at t
    linarith only [h,ew,t,fine]
  have ha : |‖A‖-‖B-u‖| ≤ 1.6*G.s := by
    have t := G.radial j (x+G.rot j u+G.rot j (v e-B)) (B-u)
    rw [G.rot_sub,G.rot_sub,show x+G.rot j u+(G.rot j (v e)-G.rot j B)+
      (G.rot j B-G.rot j u)=A by unfold A;abel,← G.rot_sub] at t
    exact t.trans ((norm_add_le _ _).trans (by rw [G.rot_norm];linarith only [h,fine,eb,G.hs]))
  have hm : |‖M‖-‖B*(1-U)‖| ≤ 1.6*G.s := by
    have t := G.radial j Y (m-w)
    rw [G.rot_sub,show Y+(G.rot j m-G.rot j w)=M by unfold Y M;abel] at t
    exact (abs_sub_le _ ‖m-w‖ _).trans (by linarith only [t,em,fine,hy,G.hs])
  have hd : |‖D‖-G.C| ≤ 3*G.s := by
    have t := G.radial j Y (v l)
    rw [show ‖v l‖=‖G.z‖ by unfold v ray;rw [norm_mul,show ‖dir G.t l‖=1 from unit _,mul_one]] at t
    exact (abs_sub_le _ ‖G.z‖ _).trans (by linarith only [t,hy,G.centre,G.hs])
  have el := G.layers eq ok
  have hx' : x ∈ G.S (j+e) := by rwa [G.period i _ el.1]
  have hy' : x+G.rot j w ∈ G.S (j+l) := G.disk _ _ (hy.trans (by linarith [G.hs]))
  rw [Runs]
  refine ⟨el,A,M,D,⟨hx',first _ _ ha,?_⟩,⟨middle _ _ hm,first _ _ ha,?_⟩,
    ⟨middle _ _ hm,G.ring _ _ hd,?_⟩,⟨hy',G.ring _ _ hd,?_⟩⟩ <;>
    simp only [A,M,D,Y,w,m,v,rot_add,rot_sub,rot_ray] <;> ring

end RegularDissection.Frame.Direct.Diagram
