import RegularDissection.PairRoute28

/- All coordinates and all displacements in this file are at physical scale. -/
noncomputable section
namespace RegularDissection.Frame.Phase28

structure Cell where
  x : ℝ
  y : ℝ
  hx : -1/2 ≤ x ∧ x < 1/2
  hy : -1/2 ≤ y ∧ y < 1/2

structure Basis where
  A : ℂ
  B : ℂ
  det : A.re*B.im-A.im*B.re ≠ 0

def Basis.lin (g : Basis) (x y : ℝ) := (x:ℂ)*g.A + (y:ℂ)*g.B
def Basis.point (g : Basis) (p : Cell) := g.lin p.x p.y
def Residue (g : Basis) (z : ℂ) (p : Cell) : Prop :=
  ∃ m n : ℤ, z = g.lin (p.x+m) (p.y+n)

variable {g : Basis} {p q : Cell} {z : ℂ}

theorem scalar_unique {x y : ℝ} (hx : -1/2 ≤ x ∧ x < 1/2) (hy : -1/2 ≤ y ∧ y < 1/2)
    {m n : ℤ} (he : x+m = y+n) : x = y := by
  have h1 : (m:ℝ) < n+1 := by linarith
  have h2 : (n:ℝ) < m+1 := by linarith
  have h3 : m < n+1 := by exact_mod_cast h1
  have h4 : n < m+1 := by exact_mod_cast h2
  rw [show m=n by omega] at he
  exact add_right_cancel he

theorem linear_unique {x y u v : ℝ} (h : g.lin x y = g.lin u v) : x=u ∧ y=v := by
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp only [Basis.lin,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at a b
  constructor
  · apply mul_right_cancel₀ g.det
    linarith only [congrArg (fun t : ℝ => t*g.B.im) a,congrArg (fun t : ℝ => t*g.B.re) b]
  · apply mul_right_cancel₀ g.det
    linarith only [congrArg (fun t : ℝ => t*g.A.im) a,congrArg (fun t : ℝ => t*g.A.re) b]

theorem Residue.unique (h : Residue g z p) (h' : Residue g z q) : p=q := by
  obtain ⟨m,n,rfl⟩ := h
  obtain ⟨u,v,he⟩ := h'
  obtain ⟨a,b⟩ := linear_unique he
  have hx := scalar_unique p.hx q.hx a
  have hy := scalar_unique p.hy q.hy b
  cases p
  cases q
  simp_all only

theorem initial (g : Basis) (p : Cell) : Residue g (g.point p) p :=
  ⟨0,0,by simp [Basis.point]⟩

theorem Residue.move (h : Residue g z p) (m n : ℤ) :
    Residue g (z+g.lin m n) p := by
  obtain ⟨u,v,rfl⟩ := h
  refine ⟨u+m,v+n,?_⟩
  unfold Basis.lin
  push_cast
  ring

def oriented (A : ℂ) (reverse : Bool) := if reverse then -A else A

theorem Residue.axis (h : Residue g z p) {w : ℂ} {ra rb : Bool}
    (hw : w-z = oriented g.A ra ∨ w-z = oriented g.B rb) : Residue g w p := by
  have he : ∃ i j : ℤ, w-z = g.lin i j := by
    rcases hw with ha|hb
    · cases ra
      · exact ⟨1,0,by simpa [Basis.lin,oriented] using ha⟩
      · exact ⟨-1,0,by simpa [Basis.lin,oriented] using ha⟩
    · cases rb
      · exact ⟨0,1,by simpa [Basis.lin,oriented] using hb⟩
      · exact ⟨0,-1,by simpa [Basis.lin,oriented] using hb⟩
  obtain ⟨i,j,t⟩ := he
  have hr := h.move i j
  rwa [← t,show z+(w-z) = w by ring] at hr

end RegularDissection.Frame.Phase28
