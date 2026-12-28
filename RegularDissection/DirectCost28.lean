import RegularDissection.DirectBalance28
import RegularDissection.DirectSlot28

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

theorem cost {m : ℕ} {D : Finset (Fin m × ℂ)} {w : Fin m × ℂ → ℝ}
    {M : ℝ} (nn : 0 ≤ M) (bound : ∀ t ∈ D, |w t| ≤ M)
    (a : ℤ) (b : ℂ) (P : Script) (d : ℤ) (f : Fin m → ℂ) :
    |∑ t ∈ D, w t * G.flux (hit m a b) P (t.1.val+d) (t.2+f t.1)| ≤
      4*P.size*M := by
  induction P generalizing d f with
  | empty => simp [flux,Script.size]
  | quad e r g l =>
    let h := fun j : Fin m => G.delta (j.val+d) e r
    let k := fun j : Fin m => G.delta (j.val+d) g l
    have A := abs_le.mp (slot nn bound a b (d+e) f)
    have B := abs_le.mp (slot nn bound a b (d+r) (fun j => f j+h j))
    have C := abs_le.mp (slot nn bound a b (d+g) (fun j => f j+h j))
    have F := abs_le.mp (slot nn bound a b (d+l) (fun j => f j+(h j+k j)))
    simp only [flux,Script.size,Nat.cast_one,mul_sub,mul_add,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,add_assoc]
    apply abs_le.mpr
    constructor <;> linarith only [A.1,A.2,B.1,B.2,C.1,C.2,F.1,F.2]
  | back P ih =>
    simp only [flux,Script.size,add_sub_assoc,mul_neg,Finset.sum_neg_distrib,abs_neg]
    exact ih d (fun j => f j-G.net P (j.val+d))
  | thenDo P Q ih ih' =>
    simp only [flux,Script.size,add_assoc,mul_add,Finset.sum_add_distrib,Nat.cast_add]
    exact (abs_add_le _ _).trans ((add_le_add (ih d f)
      (ih' d (fun j => f j+G.net P (j.val+d)))).trans_eq (by ring))
  | shift r P ih =>
    simp only [flux,Script.size,add_assoc]
    exact ih (d+r) f

theorem charge {m : ℕ} {D : Finset (Fin m × ℂ)} {w : Fin m × ℂ → ℝ}
    {M : ℝ} (nn : 0 ≤ M) (bound : ∀ t ∈ D, |w t| ≤ M)
    (a : ℤ) (b : ℂ) (P : Script) :
    |∑ t ∈ D, w t * G.flux (hit m a b) P t.1.val t.2| ≤ 4*P.size*M := by
  simpa only [add_zero] using G.cost nn bound a b P 0 (fun _ => 0)

end RegularDissection.Frame.Direct.Diagram
