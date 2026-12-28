import RegularDissection.CenterIncident28
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram

variable {G : Diagram} {i j : ℤ} {x y : ℂ} {L : List (ℤ × ℤ)} {check : Prop}

theorem Road.translate_free (p : G.Road check i x j y L) (t : ℂ) :
    G.Road False i (t+x) j (t+y) L := by
  induction p with
  | stay h _ => exact .stay h False.elim
  | pair l r q e _ => exact .pair l r q (by rw [add_assoc,add_assoc,e]) False.elim
  | back _ h => exact h.back
  | join _ _ h k => exact h.join k

variable (G)
def abstractMove (l r : Bool) (i j : ℤ) (u : ℂ) : Prop :=
  ∃ a b : ℤ, (G.modulus l:ℤ) ∣ a-i ∧ (G.modulus r:ℤ) ∣ b-j ∧
    ∃ L, G.Road False a (G.foot l a) b (u+G.foot r b) L

theorem transfer {l r : Bool} {u : ℂ} {a b : ℤ} (p : G.abstractMove l r i j u)
    (h : (G.modulus l:ℤ) ∣ a-i) (k : (G.modulus r:ℤ) ∣ b-j) :
    G.link a b (u+G.foot r b-G.foot l a) := by
  obtain ⟨c,d,hc,hd,L,q⟩ := p
  have first := G.change_foot l h hc
  have last := G.change_foot r hd k
  convert (first.join q.abstract_path).join last using 1
  abel

end RegularDissection.Frame.Direct.Diagram
