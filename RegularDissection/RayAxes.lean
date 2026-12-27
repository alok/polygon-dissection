import RegularDissection.RayPatch

/-! Compatibility with a directed step is preserved under reindexing.
Negating the step exchanges the two rotational orbits. -/
noncomputable section
open Pentagon
namespace RegularDissection.Tri
variable {n s : ℕ} {A : Plane} {F : Point → Weight} {b : Bool} {d e : Point}

def step (x d : Point) (j : ℕ) : Point :=
  (x.1+(j+1:ℤ)*d.1,x.2+(j+1:ℤ)*d.2)

def Along (n : ℕ) (A : Plane) (b : Bool) (F : Point → Weight) (d : Point) :=
  ∃ i : Fin n, ∀ x : Point, ∀ j : ℕ, F (step x d j) = shift ((j+1 : ℝ) • side i A b) (F x)

theorem Along.pull (h : Along n A b F e) {a : Point → Point}
    (he : ∀ x j, a (step x d j) = step (a x) e j) : Along n A b (F ∘ a) d := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun x j => by simp only [Function.comp_apply,he,hi]⟩

theorem Along.neg (h : Along n A b F d) (hA : reflectLinear A = -A) :
    Along n A (!b) F (-d) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  intro x j
  have he : step (step x (-d) j) d j = x := by simp [step]
  have hr := hi (step x (-d) j) j
  rw [he] at hr
  rw [hr,side_flip i hA]
  funext z
  simp [shift]

theorem Along.start [NeZero n] (h : Along n A b F d) (s : ℕ) {x : Point} (hp : HasRule (F x)) :
    Fits n s A (dihedralSum n (F x) + ∑ j : Fin s, face n b (F (step x d j))) := by
  obtain ⟨i,hi⟩ := h
  simp_rw [hi]
  exact ray hp b s A i

structure Grid (n : ℕ) (A : Plane) (b : Bool) (F : Point → Weight) : Prop where
  rule : ∀ x, HasRule (F x)
  up : Along n A b F (0,1)
  left : Along n A b F (-1,0)
  down : Along n A b F (1,-1)

namespace Grid

theorem shift (h : Grid n A b F) (v : Point) : Grid n A b (F ∘ (v+·)) := by
  refine ⟨fun x => h.rule _,h.up.pull ?_,h.left.pull ?_,h.down.pull ?_⟩
  all_goals intros; apply Prod.ext <;> simp [step,add_assoc]

theorem cycle (h : Grid n A b F) : Grid n A b (F ∘ Tri.cycle) := by
  refine ⟨fun x => h.rule _,h.left.pull ?_,h.down.pull ?_,h.up.pull ?_⟩
  all_goals intros; simp [step,Tri.cycle]
  all_goals omega

theorem swap (h : Grid n A b F) : Grid n A b (F ∘ Tri.swap) := by
  refine ⟨fun x => h.rule _,h.up.pull ?_,h.down.pull ?_,h.left.pull ?_⟩
  all_goals intros; simp [step,Tri.swap]
  all_goals omega

theorem neg (h : Grid n A b F) (hA : reflectLinear A = -A) :
    Grid n A (!b) (F ∘ Neg.neg) := by
  refine ⟨fun x => h.rule _,(h.up.neg hA).pull ?_,(h.left.neg hA).pull ?_,(h.down.neg hA).pull ?_⟩
  all_goals intros; simp [step]
  all_goals omega

end Grid
end RegularDissection.Tri
