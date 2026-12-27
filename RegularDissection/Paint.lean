import RegularDissection.PlaneRule
import RegularDissection.Table

/-! Simultaneous replacement of the incident lists at centres of one colour. -/
noncomputable section
open Pentagon Set Filter
open scoped Classical
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b) {R : ℕ}
  {E T : Set Plane} {q : Plane → Prop} {p : Plane}

def Apart (R : ℕ) (T : Set Plane) (q : Plane → Prop) :=
  ∀ p ∈ T, q p → ∀ r, q r → ∀ (x y : D.Window R) i j,
    D.source x.val i p = D.source y.val j r → p = r

def Free (R : ℕ) (p : Plane) :=
  ∀ (x y : D.Window R) i j, D.source x.val i p = D.source y.val j p →
    D.source x.val i = D.source y.val j

theorem almost_free (R : ℕ) : ∀ᶠ p in residual Plane, D.Free R p := by
  unfold Free
  exact eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventual_distinct _ _

def active (q : Plane → Prop) (E : Set Plane) (p : Plane) := q p ∧ 3 ≤ D.count E p

def changeAt (R : ℕ) (E : Set Plane) (p : Plane) (x : D.Window R) (i : Label a) :=
  ¬ (D.input R E p x i ↔ D.table (D.input R E p) x i)

def flips (R : ℕ) (q : Plane → Prop) (E : Set Plane) : Set Plane :=
  {z | ∃ (x : D.Window R) (i : Label a), let p := (D.source x.val i).symm z
    D.active q E p ∧ D.changeAt R E p x i}

def paint (R : ℕ) (q : Plane → Prop) (E : Set Plane) : Set Plane :=
  {z | ¬ (z ∈ E ↔ z ∈ D.flips R q E)}

theorem input_rule (h : PlaneRule (· ∈ E)) (f : D.Bits R → Prop) :
    PlaneRule (fun p => f (D.input R E p)) := by
  let u (p : Plane) (i : D.Window R × Label a) := D.input R E p i.1 i.2
  exact PlaneRule.lookup (f := u) (fun i => h.comp (D.source i.1.val i.2)) (fun v => f (Function.curry v))

theorem paint_rule (R : ℕ) (hq : PlaneRule q) (he : PlaneRule (· ∈ E)) :
    PlaneRule (· ∈ D.paint R q E) := by
  have ha : PlaneRule (D.active q E) := hq.both ((D.input_rule he (fun u => 3 ≤ D.number u (D.root R))).congr
    (q := fun p => 3 ≤ D.count E p) fun p => by rw [D.number_root])
  apply he.toggle
  change PlaneRule (fun z => z ∈ D.flips R q E)
  simp only [flips,mem_ofPred_eq]
  apply PlaneRule.some; intro x
  apply PlaneRule.some; intro i
  exact (ha.both (D.input_rule he (fun u => ¬ (u x i ↔ D.table u x i)))).comp (D.source x.val i).symm

theorem flip_iff {z : Plane} : z ∈ D.flips R q E ↔
    ∃ p, D.active q E p ∧ ∃ (x : D.Window R) (i : Label a), D.changeAt R E p x i ∧ D.source x.val i p = z := by
  constructor
  · rintro ⟨x,i,ha,hx⟩
    exact ⟨_,ha,x,i,hx,IsometryEquiv.apply_symm_apply _ _⟩
  rintro ⟨p,ha,x,i,hx,rfl⟩
  exact ⟨x,i,by simpa only [IsometryEquiv.symm_apply_apply] using And.intro ha hx⟩

theorem input_paint (hp : p ∈ T) (hq : D.Apart R T q) (ha : D.active q E p)
    (hf : D.Free R p) (hc : D.Change (D.input R E p) (D.table (D.input R E p))) :
    D.input R (D.paint R q E) p = D.table (D.input R E p) := by
  funext x i
  have he : D.source x.val i p ∈ D.flips R q E ↔ D.changeAt R E p x i := by
    rw [D.flip_iff]
    refine ⟨?_,fun h => ⟨_,ha,x,i,h,rfl⟩⟩
    rintro ⟨r,hr,y,j,hj,e⟩
    obtain rfl := hq p hp ha.1 r hr.1 x y i j e.symm
    have h := hf y x j i e
    unfold changeAt at hj ⊢
    rw [hc.coherent y j x i h] at hj
    unfold input at hj ⊢
    rwa [h] at hj
  apply propext
  change (¬ (D.source x.val i p ∈ E ↔ D.source x.val i p ∈ D.flips R q E)) ↔ _
  rw [he]
  unfold changeAt input
  tauto

end RegularDissection.Blocks.Steps
