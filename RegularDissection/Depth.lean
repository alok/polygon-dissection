import RegularDissection.Initial

/-! Basic estimates for balls contained in the polygon. -/
noncomputable section
open Set Pentagon
open OddFour (polygon vertex reflect_mem_polygon_iff)
namespace RegularDissection
variable {n : ℕ} {d s t : ℝ} {x : Plane}

theorem enlarged_convex (n : ℕ) (s : ℝ) : Convex ℝ (enlarged n s) :=
  (convex_convexHull ℝ (range (vertex n))).linear_preimage
    (s⁻¹ • LinearMap.id (R := ℝ) (M := Plane))

theorem deep_convex (n : ℕ) (s d : ℝ) : Convex ℝ {x | deep n s d x} := by
  intro x hx y hy u v hu hv he w hw
  have e := enlarged_convex n s (hx w hw) (hy w hw) hu hv he
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul] at e
  exact e

theorem deep.shift (h : deep n s d x) {u : Plane} (hu : ‖u‖ + t ≤ d) :
    deep n s t (x + u) := by
  intro z hz
  rw [add_assoc]
  exact h _ ((norm_add_le _ _).trans ((add_le_add_right hz _).trans hu))

theorem deep.spin (h : deep n s d x) (i : Fin n) : deep n s d (RegularDissection.spin i x) := by
  intro u hu
  obtain ⟨u,rfl⟩ := (RegularDissection.spin i).surjective u
  rw [← map_add]
  exact spin_enlarged i (h _ (by simpa using hu))

theorem deep.reflect (h : deep n s d x) : deep n s d (reflectLinear x) := by
  intro u hu
  obtain ⟨u,rfl⟩ := reflectLinear.surjective u
  change s⁻¹ • (reflectLinear x + reflectLinear u) ∈ polygon n
  rw [← map_add,← map_smul]
  exact reflect_mem_polygon_iff.mpr (h _ (by simpa using hu))

theorem deep.branch {a b : ℕ} [NeZero b] (i : Blocks.Index a)
    (h : deep (a*b) s d x) : deep (a*b) s d (Blocks.branch b i x) := by
  rcases i with ⟨i,_|_⟩
  · exact h.spin (-Blocks.high b i)
  exact (h.spin (-Blocks.high b i)).reflect

theorem deep.from_branch {a b : ℕ} [NeZero a] [NeZero b] (i : Blocks.Index a)
    (h : deep (a*b) s d (Blocks.branch b i x)) : deep (a*b) s d x := by
  suffices he : deep (a*b) s d (RegularDissection.spin (-Blocks.high b i.1) x) by
    simpa only [spin_spin_neg] using he.spin (Blocks.high b i.1)
  rcases i with ⟨i,_|_⟩
  · exact h
  change deep (a*b) s d (reflectLinear (RegularDissection.spin (-Blocks.high b i) x)) at h
  simpa only [Blocks.Steps.reflect_twice] using h.reflect

end RegularDissection
