import RegularDissection.Strips

/-! The square is the four-vertex case of translation strips.
The prototype is one closed parallelogram. -/
noncomputable section
open Set Pentagon
open OddFour (vertex polygon)
namespace RegularDissection

theorem Parallelogram.hull (p u v : Plane) :
    convexHull ℝ ({p,p+u,p+u+v,p+v} : Set Plane) = parallelogram p u v := by
  refine Subset.antisymm (convexHull_min ?_ (Parallelogram.convex p u v)) ?_
  · intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨0, by simp,0,by simp,by simp⟩
    · exact ⟨1, by simp,0,by simp,by simp⟩
    · exact ⟨1, by simp,1,by simp,by simp⟩
    exact ⟨0, by simp,1,by simp,by simp⟩
  rw [Parallelogram.diagonal]
  refine union_subset (convexHull_mono ?_) (convexHull_mono ?_) <;>
    intro x hx <;> simp only [mem_insert_iff,mem_singleton_iff] at hx ⊢ <;> tauto

theorem square_frame :
    polygon 4 = parallelogram !₂[1,0] !₂[-1,1] !₂[-1,-1] := by
  let p : Plane := !₂[1,0]
  let u : Plane := !₂[-1,1]
  let v : Plane := !₂[-1,-1]
  have h0 : vertex 4 0 = p := by simp [vertex,p]
  have h1 : vertex 4 1 = p+u := by
    change (!₂[Real.cos (2*Real.pi*((1:ℕ):ℝ)/(4:ℕ)),Real.sin (2*Real.pi*((1:ℕ):ℝ)/(4:ℕ))] : Plane) = _
    rw [show 2*Real.pi*((1:ℕ):ℝ)/(4:ℕ) = Real.pi/2 by push_cast; ring]
    apply Plane.ext <;> norm_num [p,u]
  have h2 : vertex 4 2 = p+u+v := by
    change (!₂[Real.cos (2*Real.pi*((2:ℕ):ℝ)/(4:ℕ)),Real.sin (2*Real.pi*((2:ℕ):ℝ)/(4:ℕ))] : Plane) = _
    rw [show 2*Real.pi*((2:ℕ):ℝ)/(4:ℕ) = Real.pi by push_cast; ring]
    apply Plane.ext <;> norm_num [p,u,v]
  have h3 : vertex 4 3 = p+v := by
    change (!₂[Real.cos (2*Real.pi*((3:ℕ):ℝ)/(4:ℕ)),Real.sin (2*Real.pi*((3:ℕ):ℝ)/(4:ℕ))] : Plane) = _
    rw [show 2*Real.pi*((3:ℕ):ℝ)/(4:ℕ) = Real.pi + Real.pi/2 by push_cast; ring]
    apply Plane.ext <;> norm_num [p,v,Real.cos_add,Real.sin_add]
  have he : range (vertex 4) = {p,p+u,p+u+v,p+v} := by
    ext x
    simp only [mem_range,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
    rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,h0⟩
    · exact ⟨1,h1⟩
    · exact ⟨2,h2⟩
    exact ⟨3,h3⟩
  rw [polygon,he,Parallelogram.hull]

theorem square_all {k : ℕ} (hk : 0 < k) : CanDissect 4 k := by
  unfold CanDissect
  rw [square_frame]
  exact ⟨_,_,Parallelogram.strips _ (by norm_num [planeDet]) hk⟩

end RegularDissection
