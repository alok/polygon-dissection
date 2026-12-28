import RegularDissection.DirectSnap28
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

theorem labels {B U Z : ℂ} (b : ‖B‖=‖G.z‖) (u : ‖U‖=1) (z : ‖Z‖=1)
    (short : ‖offset B U Z‖ ≤ 2*‖G.z‖) :
    ∃ e f g l : ℤ, sameLayers G.p G.q 0 e f g l ∧
      let v := ray G.z G.t
      let m := v e-v f
      let w := m+v g-v l
      ‖w-offset B U Z‖ ≤ G.err ∧ ‖v e-B‖ ≤ G.err ∧
      |‖m-w‖-‖B*(1-U)‖| ≤ G.err := by
  have ht := G.hs.trans_le G.len
  have hp := mul_pos (Nat.cast_pos.mpr G.hp) G.ht
  have hq := mul_pos (Nat.cast_pos.mpr G.hq) G.ht
  obtain ⟨j,a⟩ := round G.z B b hp
  obtain ⟨r,c⟩ := round 1 U (by rw [u,norm_one]) hq
  obtain ⟨s,d⟩ := round 1 Z (by rw [z,norm_one]) hp
  rw [one_mul,norm_one,one_mul] at c d
  let e : ℤ := G.p*j
  let f : ℤ := e+G.q*r
  let g : ℤ := f+G.p*s
  let l : ℤ := e+G.p*s
  refine ⟨e,f,g,l,⟨⟨j,by simp [e]⟩,⟨r,by unfold f;ring⟩,⟨s,by unfold g;ring⟩,
    ⟨-r,by dsimp [g,l,f];ring⟩,⟨j+s,by dsimp [l,e];ring⟩⟩,?_⟩
  let A := G.z*dir (G.p*G.t) j
  let V := dir (G.q*G.t) r
  let W := dir (G.p*G.t) s
  have v : ‖V‖=1 := unit _
  have w : ‖W‖=1 := unit _
  have na : ‖A‖=‖G.z‖ := by rw [norm_mul,show ‖dir (G.p*G.t) j‖=1 from unit _,mul_one]
  have E : ray G.z G.t e = A := by
    have j' : dir G.t e=dir (G.p*G.t) j := by simpa [dir,turn,e] using translate G.t 0 G.p j
    rw [ray,j']
  have F : ray G.z G.t f = A*V := by unfold ray f;rw [translate,← mul_assoc];rw [← E];rfl
  have H : ray G.z G.t g = A*V*W := by unfold ray g;rw [translate,← mul_assoc];rw [← F];rfl
  have L : ray G.z G.t l = A*W := by unfold ray l;rw [translate,← mul_assoc];rw [← E];rfl
  dsimp only
  rw [E,F,H,L]
  have t : ‖1-U‖*‖1-Z‖ ≤ 2 := by
    rw [offset,norm_mul,norm_mul,b,mul_assoc,mul_comm 2] at short
    exact le_of_mul_le_mul_left short ht
  have g₁ := mul_nonneg ht.le hp.le
  have g₂ := mul_nonneg ht.le hq.le
  unfold err
  refine ⟨?_,a.trans (by linarith only [g₁,g₂]),?_⟩
  · rw [show A-A*V+A*V*W-A*W=offset A V W by unfold offset;ring]
    exact snap ht.le hq.le na v z a c d t
  · rw [show A-A*V-(A-A*V+A*V*W-A*W)=A*(1-V)*W by ring,
      norm_mul,w,mul_one,norm_mul A (1-V),norm_mul B (1-U),na,b,← mul_sub,abs_mul,
      abs_of_pos ht]
    have k := abs_norm_sub_norm_le (1-V) (1-U)
    rw [show 1-V-(1-U)=U-V by ring,norm_sub_rev U V] at k
    exact (mul_le_mul_of_nonneg_left (k.trans c) ht.le).trans (by linarith only [g₁,g₂])

end RegularDissection.Frame.Direct.Diagram
