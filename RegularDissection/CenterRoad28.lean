import RegularDissection.CenterLink28
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
open Center

/-- Each entry records a forward and a backward physical label.
    Incidence at all visited points is required exactly when check is true. -/
inductive Road (G : Diagram) (check : Prop) :
    ℤ → ℂ → ℤ → ℂ → List (ℤ × ℤ) → Prop
  | stay {i j x} (s : (G.p:ℤ) ∣ j-i) (ok : check → x ∈ G.S i) :
      Road G check i x j x []
  | pair {i j x y a b} (l : (G.p:ℤ) ∣ a-i) (r : (G.p:ℤ) ∣ b-j)
      (q : (G.q:ℤ) ∣ b-a) (e : x+ray G.z G.t a=y+ray G.z G.t b)
      (ok : check → G.edge a x (x+ray G.z G.t a) ∧ G.edge b y (x+ray G.z G.t a)) :
      Road G check i x j y [(a,b)]
  | back {i j x y L} (a : Road G check i x j y L) :
      Road G check j y i x (L.reverse.map Prod.swap)
  | join {i j k x y z L M} (a : Road G check i x j y L) (b : Road G check j y k z M) :
      Road G check i x k z (L++M)

variable {G : Diagram} {i j : ℤ} {x y : ℂ} {L : List (ℤ × ℤ)} {check : Prop}

theorem Road.abstract_path (p : G.Road check i x j y L) : G.link i j (y-x) := by
  induction p with
  | stay h _ => simpa using G.same_source h
  | @pair i j x y a b l r q e _ =>
    have r' : (G.p:ℤ) ∣ j-b := by simpa only [neg_sub] using dvd_neg.mpr r
    have h := ((G.same_source l).join (G.shared_target q)).join (G.same_source r')
    rw [zero_add,add_zero,show ray G.z G.t a-ray G.z G.t b=y-x by linear_combination e] at h
    exact h
  | back _ h => simpa only [neg_sub] using h.rev
  | @join i j k x y z _ _ _ _ a b =>
    simpa only [show y-x+(z-y)=z-x by abel] using a.join b

theorem Road.forget (p : G.Road check i x j y L) : G.Road False i x j y L := by
  induction p with
  | stay s _ => exact .stay s False.elim
  | pair l r q e _ => exact .pair l r q e False.elim
  | back _ a => exact a.back
  | join _ _ a b => exact a.join b

variable (G)
theorem core_edge (a : ℤ) {u : ℂ} (hu : ‖u‖ ≤ 2*G.s) :
    G.edge a u (u+ray G.z G.t a) := by
  refine ⟨G.disk a _ hu, G.ring _ _ ?_, rfl⟩
  have w := abs_le.mp (abs_norm_sub_norm_le (u+ray G.z G.t a) (ray G.z G.t a))
  rw [add_sub_cancel_right, show ‖ray G.z G.t a‖=‖G.z‖ by
    rw [ray,norm_mul,show ‖dir G.t a‖=1 from unit _,mul_one]] at w
  obtain ⟨c,d⟩ := abs_le.mp G.centre
  apply abs_le.mpr
  constructor <;> linarith [w.1,w.2,G.hs]

end RegularDissection.Frame.Direct.Diagram
