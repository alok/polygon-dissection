import RegularDissection.MirrorRows

/-! Two outer parallelograms and a chain of half-rhombi. The point at
which the central strip starts is free. -/
noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.MirrorRows

def lower (l : ℝ) (_x y : ℝ) := l ≤ y ∧ y < 0
def upper (r m : ℝ) (_x y : ℝ) := m ≤ y ∧ y ≤ r
def middle (m : ℝ) (x y : ℝ) := (0 ≤ y ∧ y < m) ∧ Int.fract x < Int.fract y

def portion (l r m w x y : ℝ) :=
  row (lower l) id w x y + row (upper r m) (fun q => q-m) w x y +
  row (middle m) (fun _ => 0) w x y

def piece (G : Grid) (l r m : ℝ) : Weight := fun z => portion l r m 1 (G.p z) (G.q z)

theorem piece_rule (G : Grid) (l r m : ℝ) (hm : 1 ≤ m) : HasRule (piece G l r m) := by
  let A := {z : Plane | (l ≤ G.q z ∧ G.q z < 0) ∧ 0 ≤ G.p z-G.q z ∧ G.p z-G.q z < 1}
  let B := {z : Plane | (m ≤ G.q z ∧ G.q z ≤ r) ∧
    0 ≤ G.p z-(G.q z-m) ∧ G.p z-(G.q z-m) < 1}
  let R := fun x y : ℝ => (0 ≤ y ∧ y < m) ∧ 0 ≤ x ∧ x < 1
  have ha : HasRule (mark A) := by
    apply HasRule.mark
    exact (((Coordinate.const l).le G.second).both (G.second.lt (.const 0))).both
      (((Coordinate.const 0).le (G.first.sub G.second)).both ((G.first.sub G.second).lt (.const 1)))
  have hb : HasRule (mark B) := by
    apply HasRule.mark
    have h := G.first.sub (G.second.sub (.const m))
    exact (((Coordinate.const m).le G.second).both (G.second.le (.const r))).both
      (((Coordinate.const 0).le h).both (h.lt (.const 1)))
  have hc : HasRule (G.selected R) := by
    apply G.rule (B := m)
    · exact (((Coordinate.const 0).le G.second).both (G.second.lt (.const m))).both
        (((Coordinate.const 0).le G.first).both (G.first.lt (.const 1)))
    intro x y h
    simp only [R,mem_Icc] at *
    grind
  have he : piece G l r m = mark A + mark B + G.selected R := by
    funext z
    simp only [piece,portion,row,mark_apply,Pi.add_apply,lower,upper,middle,A,B,mem_ofPred_eq,
      Grid.selected_apply,bit,id_eq,sub_zero,R]
    by_cases h : Int.fract (G.p z) < Int.fract (G.q z) <;> simp [h]
  rw [he]
  exact (ha.add hb).add hc

theorem piece_count (G : Grid) (l r : ℝ) (m : ℕ) (z : Plane) :
    total (@translate m G.u) (piece G l r m) z = portion l r m m (G.p z) (G.q z) := by
  have ha := full G (lower l) id (fun _ _ _ => Iff.rfl) z m
  have hb := full G (upper r m) (fun q => q-m) (fun _ _ _ => Iff.rfl) z m
  have hc := full G (middle m) (fun _ => 0)
    (by intro x y i; simp only [middle,Int.fract_sub_natCast]) z m
  simpa only [piece,portion,total,Finset.sum_add_distrib] using
    congrArg₂ (· + ·) (congrArg₂ (· + ·) ha hb) hc

end RegularDissection.MirrorRows
