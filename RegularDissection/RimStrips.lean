import RegularDissection.Picks

/-! A single half-open middle strip is enough even in the exceptional layer. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Blocks.Steps.Picks.Lines
open Wedge
variable {a b : ℕ} [NeZero a] [NeZero b] {D : Steps a b} {p : Picks D}
    (q : p.Lines)

abbrev Idx (b : ℕ) := Option (Fin b × Bool)

def src : Idx b → Fin b
  | none => q.e
  | some i => i.1

def dst : Idx b → Fin b
  | none => q.e-1
  | some i => i.1+1

def step : Idx b → Plane
  | none => q.w
  | some (j,false) => p.L j
  | some (j,true) => p.R j

def changeU (j : Fin b) (z : Plane) := component (a*b) (q.slope j) z

def extra (j : Fin b) := if j = q.e then q.width else 0

def centre (j : Fin b) :=
  if j = q.e-1-1 then q.changeU j q.w - q.changeU j (p.R j) else 0

def side (s : ℝ) (j : Fin b) (x : Plane) :=
  u (a*b) x + q.slope j * (radial (a*b) x-s) - s/2 - q.centre j

theorem side_add (s : ℝ) (j : Fin b) (x z : Plane) :
    q.side s j (x+z) = q.side s j x + q.changeU j z := by
  simp only [side,changeU,component,u_add,radial_add]
  ring

theorem side_rule (s : ℝ) (j : Fin b) : Coordinate (q.side s j) :=
  (((u_affine _).add (((radial_affine _).sub (Coordinate.const s)).scale (q.slope j))).sub
    (Coordinate.const (s/2))).sub (Coordinate.const (q.centre j))

def half (s : ℝ) : Idx b → Set Plane
  | none => {x | 0 ≤ q.side s q.e x ∧ q.side s q.e x < q.width}
  | some (j,false) => {x | q.extra j ≤ q.side s j x}
  | some (j,true) => {x | q.side s j x < 0}

theorem half_rule (s : ℝ) (i : Idx b) : PlaneRule (· ∈ q.half s i) := by
  rcases i with _|⟨j,_|_⟩
  · exact ((Coordinate.const 0).le (q.side_rule _ _)).both ((q.side_rule _ _).lt
      (Coordinate.const q.width))
  · exact (Coordinate.const _).le (q.side_rule _ _)
  exact (q.side_rule _ _).lt (Coordinate.const _)

def patch (s l : ℝ) (i : Idx b) : Set Plane :=
  {x | x ∈ K (a*b) s ∧ s-l < radial (a*b) x ∧ x ∈ q.half s i}

def arrows (s l : ℝ) : Arrows b (Idx b) where
  start := q.src
  stop := q.dst
  send := fun i => move (q.step i)
  cell := q.patch s l
  rule := fun _ => (rule _ _).both (((Coordinate.const _).lt (radial_affine _)).both
    (q.half_rule _ _))

theorem linked (s l : ℝ) (i : Idx b) :
    D.Link ((q.arrows s l).start i) ((q.arrows s l).stop i) ((q.arrows s l).send i) := by
  rcases i with _|⟨j,_|_⟩
  · exact q.back
  · exact p.left j
  exact p.right j

theorem fill (s l : ℝ) (j : Fin b) (x : Plane) (hx : x ∈ K (a*b) s)
    (he : s-l < radial (a*b) x) :
    ∃ i, (q.arrows s l).start i = j ∧ x ∈ (q.arrows s l).cell i := by
  by_cases h : q.side s j x < 0
  · exact ⟨some (j,true),rfl,hx,he,h⟩
  by_cases h' : q.extra j ≤ q.side s j x
  · exact ⟨some (j,false),rfl,hx,he,h'⟩
  have hj : j = q.e := by
    by_contra hn
    exact h' (by rw [extra,ite_eq_right hn]; exact le_of_not_gt h)
  subst j
  simp only [extra,↓reduceIte] at h'
  exact ⟨none,rfl,hx,he,le_of_not_gt h,lt_of_not_ge h'⟩

end RegularDissection.Blocks.Steps.Picks.Lines
