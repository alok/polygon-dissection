import RegularDissection.SquareAll

/-! A planar zonotope with three generators. The defining inequalities
are valid without assuming any relation between the two vectors. -/
noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.MirrorRows

def band (u v : Plane) : Set Plane :=
  {z | ∃ x y : ℝ, x ∈ Icc (-1 : ℝ) 1 ∧ y ∈ Icc (-1 : ℝ) 1 ∧
    x-y ∈ Icc (-1 : ℝ) 1 ∧ x • u + y • v = z}

theorem band_convex (u v : Plane) : Convex ℝ (band u v) := by
  rintro _ ⟨p,q,hp,hq,hd,rfl⟩ _ ⟨s,t,hs,ht,he,rfl⟩ a b ha hb hh
  refine ⟨a*p+b*s,a*q+b*t,convex_Icc _ _ hp hs ha hb hh,
    convex_Icc _ _ hq ht ha hb hh,?_,by module⟩
  rw [show a*p+b*s-(a*q+b*t) = a*(p-q)+b*(s-t) by ring]
  exact convex_Icc _ _ hd he ha hb hh

theorem envelope {P : Set Plane} (hc : Convex ℝ P) {p u v : Plane} (h : p ∈ P)
    (hu : p+u ∈ P) (hv : p+v ∈ P) (huv : p+u+v ∈ P) : parallelogram p u v ⊆ P := by
  rw [← Parallelogram.hull]
  apply convexHull_min _ hc
  intro x hx
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> assumption

theorem contains_band {P : Set Plane} (hc : Convex ℝ P) {u v : Plane}
    (h : (0 : Plane) ∈ P) (hu : u ∈ P) (hv : v ∈ P) (h₁ : u+v ∈ P)
    (hu' : -u ∈ P) (hv' : -v ∈ P) (h₂ : -(u+v) ∈ P) : band u v ⊆ P := by
  have hA : parallelogram 0 u v ⊆ P :=
    envelope hc h (by simpa using hu) (by simpa using hv) (by simpa using h₁)
  have hB : parallelogram (-(u+v)) u v ⊆ P := by
    apply envelope hc h₂
    · rw [show -(u+v)+u = -v by abel]; exact hv'
    · rw [show -(u+v)+v = -u by abel]; exact hu'
    rw [show -(u+v)+u+v = 0 by abel]; exact h
  rintro _ ⟨x,y,hx,hy,hd,rfl⟩
  let t := max 0 (max (-x) (-y))
  have ht : t ∈ Icc (0:ℝ) 1 := by simp only [t,mem_Icc] at *; grind
  have ha : x+t ∈ Icc (0:ℝ) 1 := by simp only [t,mem_Icc] at *; grind
  have hb : y+t ∈ Icc (0:ℝ) 1 := by simp only [t,mem_Icc] at *; grind
  let z := (x+t) • u + (y+t) • v
  have h₀ : z ∈ P := hA ⟨_,ha,_,hb,by rw [zero_add]⟩
  have h₃ : z + (-(u+v)) ∈ P := hB ⟨_,ha,_,hb,by unfold z; abel⟩
  have hz := hc.add_smul_mem h₀ h₃ ht
  rwa [show z + t • (-(u+v)) = x • u + y • v by unfold z; module] at hz

end RegularDissection.MirrorRows
