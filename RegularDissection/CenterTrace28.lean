import RegularDissection.CenterAll28

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

def pairShift (e : ℤ × ℤ) := ray G.z G.t e.1-ray G.z G.t e.2
def sumShift (L : List (ℤ × ℤ)) := (L.map G.pairShift).sum
def active (a : ℤ) (x : ℂ) := G.edge a x (x+ray G.z G.t a)

/-- There is no choice of auxiliary layers or points in this test. -/
def read : List (ℤ × ℤ) → ℂ → Prop
  | [],_ => True
  | e::L,x => G.active e.1 x ∧ G.active e.2 (x+G.pairShift e) ∧ read L (x+G.pairShift e)

theorem sumShift_cons (e) (L) : G.sumShift (e::L) = G.pairShift e+G.sumShift L := by simp [sumShift]
theorem sumShift_add (L M) : G.sumShift (L++M) = G.sumShift L+G.sumShift M := by simp [sumShift]

theorem sumShift_back (L) : G.sumShift (L.reverse.map Prod.swap) = -G.sumShift L := by
  induction L with
  | nil => simp [sumShift]
  | cons e L h =>
    rw [List.reverse_cons,List.map_append,sumShift_add,h,sumShift_cons]
    simp only [List.map_singleton,sumShift_cons,pairShift,Prod.fst_swap,Prod.snd_swap]
    have z : G.sumShift [] = 0 := rfl
    rw [z]
    abel

theorem read_add (L M) (x) :
    G.read (L++M) x ↔ G.read L x ∧ G.read M (x+G.sumShift L) := by
  induction L generalizing x with
  | nil => simp [read,sumShift]
  | cons e L h => simp only [List.cons_append,read,h,sumShift_cons,add_assoc,and_assoc]

theorem read_back (L) (x : ℂ) :
    G.read (L.reverse.map Prod.swap) (x+G.sumShift L) ↔ G.read L x := by
  induction L generalizing x with
  | nil => simp [read]
  | cons e L h =>
    rw [List.reverse_cons,List.map_append,read_add,sumShift_cons,← add_assoc,h,sumShift_back,
      add_neg_cancel_right,List.map_singleton]
    have z : x+G.pairShift e+G.pairShift e.swap=x := by unfold pairShift; simp; abel
    simp only [read,z,Prod.fst_swap,Prod.snd_swap]
    tauto

variable {G} {i j : ℤ} {x y : ℂ} {L : List (ℤ × ℤ)} {check : Prop}
theorem Road.sumShift_eq (p : G.Road check i x j y L) : x+G.sumShift L = y := by
  induction p with
  | stay _ _ => simp [sumShift]
  | pair _ _ _ e _ =>
    simp only [sumShift,List.map_singleton,List.sum_singleton,pairShift]
    linear_combination e
  | back _ h => rw [sumShift_back,← h,add_neg_cancel_right]
  | join _ _ h k => rw [sumShift_add,← add_assoc,h,k]

theorem Road.read_ok (p : G.Road True i x j y L) : G.read L x := by
  induction p with
  | stay _ _ => trivial
  | @pair i j x y a b _ _ _ e ok =>
    obtain ⟨f,g⟩ := ok trivial
    have d : x+G.pairShift (a,b) = y := by unfold pairShift; dsimp; linear_combination e
    rw [read,d]
    exact ⟨f,by unfold active; rwa [← e],trivial⟩
  | back p h => rw [← p.sumShift_eq,read_back]; exact h
  | join p _ h k => rw [read_add,p.sumShift_eq]; exact ⟨h,k⟩

end RegularDissection.Frame.Direct.Diagram
