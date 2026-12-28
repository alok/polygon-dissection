import RegularDissection.OscPairing28
import RegularDissection.OscResidue28

noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m : ℕ} {R : Schedule G} {f : Fin m → ℂ → ℝ} {P : ℝ}

theorem Routed.source (h : R.Routed f P) (hm : 0 < m) (hp : G.p ∣ m)
    (c : ℤ → ℝ) (pc : ∀ i j : ℤ, (G.p:ℤ) ∣ j-i → c j = c i) (y : ℂ) :
    ∑ a : Fin m, c a.val * R.correction f a.val y = ∑ j, f j y*c j.val := by
  refine h.pairing (fun a => c a.val) (fun _ => y) (fun a => c a.val) y
    (U:=fun i x => if x=y then c i else 0) (V:=fun _ _ => 0)
    (fun i j d => by rw [pc _ _ d]) (fun _ _ _ => rfl) (fun _ _ => rfl) ?_
  refine Eq.trans ?_ (probe hm (c:=c) (b:=fun _ => y)
    (fun i j d => pc i j (dvd_trans (by exact_mod_cast hp : (G.p:ℤ) ∣ m) d))
    (fun _ _ _ => rfl))
  funext j x
  simp only [Diagram.gradient,sub_zero]

theorem Routed.target (h : R.Routed f P) (hm : 0 < m) (hq : G.q ∣ m)
    (ht : (m:ℝ)*G.t=2*Real.pi)
    (c : ℤ → ℝ) (pc : ∀ i j : ℤ, (G.q:ℤ) ∣ j-i → c j = c i) (y : ℂ) :
    ∑ a : Fin m, c a.val * R.correction f a.val (y-ray G.z G.t a.val) = 0 := by
  let b := fun i => y-ray G.z G.t i
  have z := h.pairing (fun a => c a.val) (fun a => b a.val) (fun _ => 0) y
    (U:=fun _ _ => 0) (V:=fun i x => if x=y then -c i else 0)
    (fun _ _ _ => rfl) (fun i j d => by rw [pc _ _ d]) (fun _ _ => by simp)
  simp only [mul_zero,Finset.sum_const_zero] at z
  apply z
  refine Eq.trans ?_ (probe hm (c:=c) (b:=b)
    (fun i j d => pc i j (dvd_trans (by exact_mod_cast hq : (G.q:ℤ) ∣ m) d))
    (fun i j d => by unfold b; rw [circle_period ht i j d]))
  funext j x
  simp only [Diagram.gradient,b,← eq_sub_iff_add_eq,zero_sub]
  split <;> simp

end RegularDissection.Frame.Central.Schedule
