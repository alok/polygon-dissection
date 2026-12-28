import RegularDissection.CenterWord28
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
open Central
variable (G : Diagram) {m : ℕ}

theorem pick_label (hm : 0 < m) (cycle : (m:ℝ)*G.t=2*Real.pi) (i : ℤ) {r : ℕ}
    (hr : 0 < r) (div : r ∣ m) {w : ℂ} (hw : ‖w‖=‖G.z‖) :
    ∃ a : Fin m, (r:ℤ) ∣ a.val-i ∧ ‖ray G.z G.t a.val-w‖ ≤ ‖G.z‖*(r*G.t/2) := by
  have n : ‖ray G.z G.t i‖ = ‖G.z‖ := by
    rw [ray,norm_mul,show ‖dir G.t i‖=1 from unit _,mul_one]
  obtain ⟨k,h⟩ := Direct.round (ray G.z G.t i) w (hw.trans n.symm)
    (mul_pos (Nat.cast_pos.mpr hr) G.ht)
  let j := i+(r:ℤ)*k
  have pm : (0:ℤ) < m := by omega
  have pos := Int.emod_nonneg j pm.ne'
  have lt := Int.emod_lt_of_pos j pm
  let a : Fin m := ⟨(j % (m:ℤ)).toNat,by omega⟩
  have rem : (a.val:ℤ) = j % (m:ℤ) := Int.toNat_of_nonneg pos
  have eq : (m:ℤ) ∣ j-a.val := by
    apply Int.modEq_iff_dvd.mp
    unfold Int.ModEq
    rw [rem,Int.emod_emod]
  refine ⟨a,?_,?_⟩
  · rw [show (a.val:ℤ)-i=(j-i)-(j-a.val) by abel]
    exact dvd_sub (show (r:ℤ) ∣ j-i from ⟨k,by unfold j;ring⟩)
      (dvd_trans (by exact_mod_cast div : (r:ℤ) ∣ m) eq)
  rw [← Schedule.circle_period (G:=G) cycle _ _ eq]
  have rot : ray G.z G.t j=ray G.z G.t i*dir (r*G.t) k := by
    unfold j ray
    rw [translate,mul_assoc]
  rw [n] at h
  rwa [rot]

def costep := ‖G.z‖*(G.p*G.t+G.q*G.t)

theorem approach (hm : 0 < m) (hp : G.p ∣ m) (hq : G.q ∣ m)
    (cycle : (m:ℝ)*G.t=2*Real.pi) (fine : G.costep ≤ G.s/2) {i : ℤ}
    {x : ℂ} (ok : x ∈ G.S i) (hx : ‖x‖ ≤ 2*‖G.z‖) :
    ∃ a b : Fin m, let u := x + (ray G.z G.t a.val-ray G.z G.t b.val)
                   ‖u‖ ≤ G.s/4 ∧ G.Road True i x b.val u [(a.val,b.val)] := by
  obtain ⟨A,W,hA,hW,e⟩ := paired (G.hs.trans_le G.len) hx
  obtain ⟨a,pa,ea⟩ := G.pick_label hm cycle i G.hp hp hW
  obtain ⟨b,qb,eb⟩ := G.pick_label hm cycle a.val G.hq hq hA
  let u := x + (ray G.z G.t a.val-ray G.z G.t b.val)
  have hu : ‖u‖ ≤ G.s/4 := by
    have id : u=(ray G.z G.t a.val-W)-(ray G.z G.t b.val-A) := by
      unfold u
      linear_combination -e
    rw [id]
    unfold costep at fine
    linarith only [fine,ea,eb,norm_sub_le (ray G.z G.t a.val-W) (ray G.z G.t b.val-A)]
  have hit : x+ray G.z G.t a.val=u+ray G.z G.t b.val := by unfold u; abel
  refine ⟨a,b,hu,.pair pa (by simp) qb hit (fun _ => ?_)⟩
  have use := G.core_edge b.val (show ‖u‖ ≤ 2*G.s by linarith [G.hs])
  have target : x+ray G.z G.t a.val ∈ G.B a.val := by
    apply G.ring
    rw [hit]
    have c := abs_le.mp (abs_norm_sub_norm_le (u+ray G.z G.t b.val) (ray G.z G.t b.val))
    rw [add_sub_cancel_right,show ‖ray G.z G.t b.val‖=‖G.z‖ by
      rw [ray,norm_mul,show ‖dir G.t b.val‖=1 from unit _,mul_one]] at c
    obtain ⟨l,r⟩ := abs_le.mp G.centre
    apply abs_le.mpr
    constructor <;> linarith [c.1,c.2,G.hs]
  exact ⟨⟨by rwa [G.period _ _ pa],target,rfl⟩,by rwa [hit]⟩

end RegularDissection.Frame.Direct.Diagram
