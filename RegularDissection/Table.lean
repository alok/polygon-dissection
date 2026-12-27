import RegularDissection.SourceUnique
import RegularDissection.Endpoint

/-! A finite table of replacements on the ball around one centre.
Coincidences in the table are identities of motions. -/
noncomputable section
open Pentagon Set SimpleGraph OddFour.Copies
open scoped Classical
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b) {R : ℕ}

abbrev Window (R : ℕ) := ↥(disk D.model.graph (0 : Node b) R)
instance finiteWindow : Finite (D.Window R) := (D.model.size _ _).1.to_subtype

def root (R : ℕ) : D.Window R := ⟨0,center_mem⟩

abbrev Bits (R : ℕ) := D.Window R → Label a → Prop
def number (u : D.Bits R) (x : D.Window R) := (Finset.univ.filter (u x)).card

def input (R : ℕ) (E : Set Plane) (p : Plane) : D.Bits R :=
  fun x t => D.source x.val t p ∈ E

theorem number_input (E : Set Plane) (p : Plane) (x : D.Window R) :
    D.number (D.input R E p) x = D.count E (base a x.val p) := rfl

theorem number_root (E : Set Plane) (p : Plane) :
    D.number (D.input R E p) (D.root R) = D.count E p := by
  rw [number_input,root,base_origin]

structure Change (u v : D.Bits R) : Prop where
  center : D.number v (D.root R) = 1
  lower : ∀ x, ∃ k : ℕ, D.number u x = D.number v x + 2*k
  internal : ∀ x t, ¬ (u x t ↔ v x t) → D.neighbor x.val t ∈ disk D.model.graph 0 R
  coherent : ∀ x t y i, D.source x.val t = D.source y.val i → (v x t ↔ v y i)

def table (u : D.Bits R) : D.Bits R := if h : ∃ v, D.Change u v then h.choose else u

def Radius (R : ℕ) : Prop :=
  ∀ (E : SimpleGraph (Node b)) (x : Node b),
    E ≤ D.model.graph → (∀ y ∈ disk D.model.graph x R, Odd (E.neighborSet y).ncard) →
      ∃ F : SimpleGraph (Node b), Lowers D.model.graph E F x R

theorem valid (hR : D.Radius R) (E : Set Plane) (p : Plane)
    (h : ∀ x : D.Window R, Odd (D.count E (base a x.val p))) :
    D.Change (D.input R E p) (D.table (D.input R E p)) := by
  suffices hex : ∃ v, D.Change (D.input R E p) v by
    rw [table,dite_eq_left hex]; exact hex.choose_spec
  obtain ⟨F,hF,hx,hdeg,hout⟩ := hR (D.selected E p) 0 (D.selected_le E p)
    (fun y hy => by rw [D.selected_count]; exact h ⟨y,hy⟩)
  let v : D.Bits R := fun x t => F.Adj x.val (D.neighbor x.val t)
  have hn (x : D.Window R) : D.number v x = (F.neighborSet x.val).ncard :=
    D.graph_count hF x.val
  refine ⟨v,(hn _).trans hx,?_,?_,fun _ _ _ _ he => D.edge_congr F he⟩
  · intro x
    rw [hn,number_input,← D.selected_count]
    exact hdeg _
  intro x t hd
  by_contra he
  apply hd
  change D.source x.val t p ∈ E ↔ F.Adj x.val (D.neighbor x.val t)
  rw [← D.selected_iff]
  exact (hout _ _ (fun h => he h.2)).symm

end RegularDissection.Blocks.Steps
