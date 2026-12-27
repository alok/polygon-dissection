import RegularDissection.BlockCover

/-! On the outer ring a point is sent towards the centre by subtracting
the appropriate multiple of the vertex on its sector. -/
noncomputable section
open Pentagon Set Filter
open OddFour (vertex polygon bit)
open scoped Classical
namespace RegularDissection.Blocks.Wedge
open Steps
variable {n N L : ℕ} {s l d : ℝ} {x : Plane}

theorem reflect_region : reflectLinear x ∈ enlarged n s ↔ x ∈ enlarged n s := by
  change s⁻¹ • reflectLinear x ∈ polygon n ↔ s⁻¹ • x ∈ polygon n
  rw [← map_smul]
  exact OddFour.reflect_mem_polygon_iff

theorem spin_region [NeZero n] (i : Fin n) :
    spin i x ∈ enlarged n s ↔ x ∈ enlarged n s := by
  refine ⟨fun h => ?_,spin_enlarged i⟩
  simpa only [spin_neg_spin] using spin_enlarged (-i) h

theorem flip_spin [NeZero n] (i : Fin n) (p : Plane) :
    reflectLinear (spin i p) = spin (-i) (reflectLinear p) := reflect_spin _ _

variable [NeZero n]

theorem reflected_offset (i : Option (Fin n)) :
    reflectLinear (offset N i) = offset N (i.map Neg.neg) := by
  have h₀ : reflectLinear (vertex n 0) = vertex n 0 := by
    change reflectIsometry _ = _
    rw [OddFour.vertex_root,Fin.val_zero,pow_zero]
    apply Pentagon.Plane.ext <;> simp
  cases i with
  | none => exact map_zero _
  | some i =>
    have h (j : Fin n) : offset N (some j) = spin j (offset N (some (0 : Fin n))) := by
      rw [offset_spin,Option.map_some,add_zero]
    rw [Option.map_some,h i,h (-i),flip_spin]
    simp only [offset,map_neg,map_nsmul,h₀]

def sector (n : ℕ) [NeZero n] (s l : ℝ) : Option (Fin n) → Set Plane
  | none => enlarged n (s-l)
  | some i => {x | x ∉ enlarged n (s-l) ∧
      ¬(spin (-i) x ∈ K n s ↔ reflectLinear (spin (-i) x) ∈ K n s)}

theorem sector_rule (hn : 3 ≤ n) (s l : ℝ) (i : Option (Fin n)) :
    PlaneRule (· ∈ sector n s l i) := by
  cases i with
  | none => exact enlarged_rule hn _
  | some i =>
    exact (enlarged_rule hn _).neg.both (((rule n s).comp (spin (-i)).toIsometryEquiv).toggle
      (((rule n s).comp reflectIsometry).comp (spin (-i)).toIsometryEquiv))

theorem sector_cover (hn : 3 ≤ n) (hs : 0 < s)
    (hsub : enlarged n (s-l) ⊆ enlarged n s) :
    (∑ i, ink (sector n s l i)) =ᶠ[residual Plane] ink (enlarged n s) := by
  filter_upwards [cover hn hs] with x hx
  rw [Finset.sum_apply,Fintype.sum_option]
  by_cases he : x ∈ enlarged n (s-l)
  · simp [sector,ink,he,hsub he]
  have convertCell (i : Fin n) : ink (sector n s l (some i)) x =
      ink (K n s) (spin (-i) x) + ink (K n s) (reflectLinear (spin (-i) x)) := by
    let E := {p | spin (-i) p ∈ K n s}
    let F := {p | reflectLinear (spin (-i) p) ∈ K n s}
    have h := congrFun (toggle E F) x
    simpa only [E,F,sector,ink,mem_ofPred_eq,he,not_false_eq_true,true_and,Pi.add_apply] using h
  have hz : ink (sector n s l none) x = 0 := by simp [sector,ink,he]
  simp only [hz,zero_add,convertCell]
  apply Eq.trans _ hx
  exact Equiv.sum_comp (Equiv.neg (Fin n)) (fun i : Fin n =>
    ink (K n s) (spin i x) + ink (K n s) (reflectLinear (spin i x)))

end RegularDissection.Blocks.Wedge
