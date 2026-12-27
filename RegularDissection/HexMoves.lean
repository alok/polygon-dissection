import RegularDissection.HexIndex

/-! Generators in three signed coordinates.  The indices transform
exactly, including the change i ↦ -i-1 for an open unit interval. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Hex
open Unified

def twist (p : XYZ) : XYZ := (-p.2.1,-p.2.2,-p.1)
def mirror (p : XYZ) : XYZ := (-p.2.2,-p.2.1,-p.1)
def offset (a b : ℤ) (p : XYZ) : XYZ := (p.1+a,p.2.1+b,p.2.2-(a:ℝ)-b)

def step (c : Code) : Code := (-c.2.1-1,-c.2.2-1,-c.1-1)
def flip (c : Code) : Code := (-c.2.2-1,-c.2.1-1,-c.1-1)
def drag (a b : ℤ) (c : Code) : Code := (c.1+a,c.2.1+b,c.2.2-a-b)

theorem reversed (i : ℤ) (x : ℝ) : strip (-i-1) (-x) ↔ strip i x := by
  unfold strip
  push_cast
  grind

theorem owns_step (c : Code) (p : XYZ) : owns (step c) (twist p) ↔ owns c p := by
  simp only [step,twist,owns,reversed]
  tauto

theorem owns_flip (c : Code) (p : XYZ) : owns (flip c) (mirror p) ↔ owns c p := by
  simp only [flip,mirror,owns,reversed]
  tauto

theorem owns_drag (c : Code) (p : XYZ) (a b : ℤ) :
    owns (drag a b c) (offset a b p) ↔ owns c p := by
  simp only [drag,offset,owns,strip,Int.cast_add,Int.cast_sub]
  grind

structure Lattice (G : Grid) where
  R : Motion
  S : Motion
  T : ℤ → ℤ → Motion
  cycle : ∀ z, coords G (R z) = twist (coords G z)
  swap : ∀ z, coords G (S z) = mirror (coords G z)
  add : ∀ a b z, coords G (T a b z) = offset a b (coords G z)

inductive Move
  | R
  | S
  | T (a b : ℤ)
  | seq (left right : Move)

def Move.index : Move → Code → Code
  | .R => step
  | .S => flip
  | .T a b => drag a b
  | .seq g h => h.index ∘ g.index

variable {G : Grid}
def Move.iso (L : Lattice G) : Move → Motion
  | .R => L.R
  | .S => L.S
  | .T a b => L.T a b
  | .seq g h => (g.iso L).trans (h.iso L)

theorem Move.acts (L : Lattice G) (g : Move) (c : Code) (x : Plane) :
    owns (g.index c) (coords G (g.iso L x)) ↔ owns c (coords G x) := by
  induction g generalizing c x with
  | R => rw [iso,index,L.cycle,owns_step]
  | S => rw [iso,index,L.swap,owns_flip]
  | T a b => rw [iso,index,L.add,owns_drag]
  | seq g h hg hh =>
    change owns (h.index (g.index c)) (coords G (h.iso L (g.iso L x))) ↔ _
    rw [hh,hg]

theorem Move.single (L : Lattice G) (g : Move) (c : Code) (x : Plane) :
    seed G (g.index c) x = seed G c ((g.iso L).symm x) := by
  have h := g.acts L c ((g.iso L).symm x)
  rw [IsometryEquiv.apply_symm_apply] at h
  simp only [seed,mark_apply]
  split_ifs <;> simp_all only [mem_ofPred_eq]
  tauto

theorem Move.many (L : Lattice G) (g : Move) (s : List Code) :
    tiles G (s.map g.index) = Common.pull (g.iso L) (tiles G s) := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    funext x
    have he := congrFun ih x
    simp only [Common.pull,tiles] at he
    simp only [tiles,Common.pull,List.map_cons,List.sum_cons,Pi.add_apply,he,g.single L]

end RegularDissection.Hex
