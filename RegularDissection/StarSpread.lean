import RegularDissection.StarRoute

noncomputable section
open Pentagon
open scoped Classical
namespace RegularDissection.Stars
open Radial

def clip (P : Plane → Prop) (p : Weight) : Weight := fun x => if P x then p x else 0
def big (G : Grid) (x : Plane) := G.p x + G.q x < 1
def row (G : Grid) (p : Weight) (b : Bool) :=
  cells G p (board (if b then 16 else 15))
def spread (G : Grid) (p : Weight) :=
  row G (clip (big G) p) true + row G (clip (fun x => ¬ big G x) p) false

def offset (G : Grid) (δ : ℝ) (l : ℕ) (e : Bool) :=
  e.toNat • G.u + l • ((-δ) • G.u)

def wrap (G : Grid) (δ : ℝ) (l : ℕ) (x : Plane) := G.p x < l*δ
def slide (G : Grid) (δ : ℝ) (l : ℕ) (p : Weight) :=
  shift (offset G δ l true) (clip (wrap G δ l) p) +
  shift (offset G δ l false) (clip (fun x => ¬ wrap G δ l x) p)

def pack (G : Grid) (δ : ℝ) (third : Bool) (p : Weight) :=
  spread G p + spread G (slide G δ 1 p) +
    if third then spread G (slide G δ 2 p) else 0

def Linear (F : Weight → Weight) := ∀ p q, F (p+q) = F p + F q

theorem clip_add (P : Plane → Prop) : Linear (clip P) := by
  intro p q
  funext x
  simp only [clip,Pi.add_apply]
  split <;> simp

theorem row_add (G : Grid) (p q : Weight) (b : Bool) :
    row G (p+q) b = row G p b + row G q b := by
  unfold row
  generalize board _ = L
  induction L with
  | nil => simp
  | cons x l ih =>
    rw [cells_cons,cells_cons,cells_cons,shift_add,ih]
    ac_rfl

theorem spread_add (G : Grid) : Linear (spread G) := by
  intro p q
  unfold spread
  rw [clip_add _ p q,clip_add _ p q,row_add,row_add]
  exact add_add_add_comm _ _ _ _

theorem slide_add (G : Grid) (δ : ℝ) (l : ℕ) : Linear (slide G δ l) := by
  intro p q
  unfold slide
  rw [clip_add _ p q,clip_add _ p q,shift_add,shift_add]
  ac_rfl

theorem pack_add (G : Grid) (δ : ℝ) (b : Bool) : Linear (pack G δ b) := by
  intro p q
  cases b <;> simp only [pack,ite_true,Bool.false_eq_true,ite_false,add_zero,
    slide_add _ _ _ p q,spread_add G _ _]
  · exact add_add_add_comm _ _ _ _
  rw [add_add_add_comm (spread G p) (spread G q)]
  exact add_add_add_comm _ _ _ _

theorem pos_level (G : Grid) (δ : ℝ) (l : ℕ) (e : Bool) (x : Point) :
    pos G δ (x.1+e.toNat,x.2,l) = atPoint G x + offset G δ l e := by
  simp only [pos,atPoint,offset,add_smul]
  abel

theorem weights_level (G : Grid) (δ : ℝ) (p : Weight) (l : ℕ) (e b : Bool) :
    weights G δ p (level (l,e,b)) = row G (shift (offset G δ l e) p) b := by
  unfold weights level row cells
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  funext y
  simp only [Function.comp_apply,pos_level,shift,sub_add_eq_sub_sub]

theorem first_level (G : Grid) (δ : ℝ) (p : Weight) (b : Bool) :
    weights G δ p (level (0,false,b)) = row G p b := by
  rw [weights_level,show offset G δ 0 false = 0 by simp [offset]]
  rw [show shift 0 p = p by funext x; simp [shift]]

def Same (p : Weight) (P : Plane → Prop) (b : Bool) := ∀ x, 0 < p x → (P x ↔ b = true)

theorem clip_constant {p : Weight} {P : Plane → Prop} (h : ∀ x, 0 < p x → P x) :
    clip P p = p ∧ clip (fun x => ¬P x) p = 0 := by
  constructor <;> funext x <;> by_cases hx : 0 < p x
  · simp [clip,h x hx]
  · simp [clip,Nat.eq_zero_of_not_pos hx]
  · simp [clip,h x hx]
  · simp [clip,Nat.eq_zero_of_not_pos hx]

theorem clip_false {p : Weight} {P : Plane → Prop} (h : ∀ x, 0 < p x → ¬P x) :
    clip P p = 0 ∧ clip (fun x => ¬P x) p = p := by
  simpa using (clip_constant h).symm

theorem row_zero (G : Grid) (b : Bool) : row G 0 b = 0 := by
  have h := row_add G 0 0 b
  simpa using (add_left_cancel (a := row G 0 b) (b := row G 0 b) (c := (0 : Weight))
    (by simpa using h.symm))

theorem spread_same {G : Grid} {p : Weight} {b : Bool} (h : Same p (big G) b) :
    spread G p = row G p b := by
  cases b
  · obtain ⟨ha,hb⟩ := clip_false (P := big G) (p := p)
      (fun x hx v => Bool.false_ne_true ((h x hx).mp v))
    rw [spread,ha,hb,row_zero,zero_add]
  · obtain ⟨ha,hb⟩ := clip_constant (P := big G) (p := p) (fun x hx => (h x hx).mpr rfl)
    rw [spread,ha,hb,row_zero,add_zero]

theorem slide_same {G : Grid} {p : Weight} {δ : ℝ} {l : ℕ} {e : Bool}
    (h : Same p (wrap G δ l) e) : slide G δ l p = shift (offset G δ l e) p := by
  cases e
  · obtain ⟨ha,hb⟩ := clip_false (P := wrap G δ l) (p := p)
      (fun x hx v => Bool.false_ne_true ((h x hx).mp v))
    rw [slide,ha,hb,show shift (offset G δ l true) 0 = 0 from rfl,zero_add]
  · obtain ⟨ha,hb⟩ := clip_constant (P := wrap G δ l) (p := p) (fun x hx => (h x hx).mpr rfl)
    rw [slide,ha,hb,show shift (offset G δ l false) 0 = 0 from rfl,add_zero]

theorem offset_eq (G : Grid) (δ : ℝ) (l : ℕ) (e : Bool) :
    offset G δ l e = ((e.toNat:ℝ)-l*δ) • G.u := by
  unfold offset
  rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_neg,neg_smul,
    sub_smul,sub_eq_add_neg]

theorem shifted (G : Grid) (x : Plane) (v : ℝ) :
    G.p (x - v • G.u) = G.p x - v ∧ G.q (x - v • G.u) = G.q x := by
  have h := G.chart.sub x (v • G.u)
  rw [Bands.Chart.step_smul,G.along_step] at h
  exact ⟨by simpa [Grid.chart,Bands.east] using congrArg Prod.fst h,
    by simpa [Grid.chart,Bands.east] using congrArg Prod.snd h⟩

end RegularDissection.Stars
