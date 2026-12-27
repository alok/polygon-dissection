import RegularDissection.Separate

/-! All constants are fixed before taking the outer radius large. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Blocks.Steps.Picks.Lines
open Wedge
variable {a b : ℕ} [NeZero a] [NeZero b] {D : Steps a b} {p : Picks D}
    (q : p.Lines) {s l : ℝ}

theorem changes (i : Idx b) {x : Plane} (hx : x ∈ q.half s i) :
    radial (a*b) (q.step i) ≤ 0 ∧
    (0 ≤ u (a*b) (q.step i) ∨ 0 ≤ q.side s (q.src i) x) ∧
    (0 ≤ Wedge.v (a*b) (q.step i) ∨ q.side s (q.src i) x ≤ q.width) := by
  rcases i with _|⟨j,_|_⟩
  · exact ⟨q.fall.le,.inr hx.1,.inr hx.2.le⟩
  · exact ⟨p.fallL j,.inr ((q.extra_nonneg j).trans hx),.inl (p.low j)⟩
  change q.side s j x < 0 at hx
  exact ⟨p.fallR j,.inl (p.high j),.inr (hx.le.trans q.nonneg)⟩

def size (l : ℝ) (i : Idx b) : ℝ :=
  let j := q.src i
  let d := |q.slope j| * l
  max (d - q.centre j - u (a*b) (q.step i))
    (d + q.centre j + q.width + l - Wedge.v (a*b) (q.step i))

theorem mapped {i : Idx b} (h : q.size l i ≤ s/2)
    {x : Plane} (hx : x ∈ q.patch s l i) : x + q.step i ∈ K (a*b) s := by
  obtain ⟨hK,hl,hf⟩ := hx
  obtain ⟨hu,hv,hr⟩ := (mem x).mp hK
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  have ha : |radial (a*b) x - s| ≤ l := abs_le.mpr ⟨by linarith,by linarith⟩
  have hb : |q.slope (q.src i) * (radial (a*b) x-s)| ≤ |q.slope (q.src i)| * l := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  obtain ⟨hd,he⟩ := abs_le.mp hb
  obtain ⟨hf₁,hf₂,hf₃⟩ := q.changes (s := s) i (x := x) hf
  apply (mem _).mpr
  refine ⟨?_,?_,?_⟩
  · rw [u_add]
    rcases hf₂ with h'|h'
    · exact add_nonneg hu h'
    unfold side at h'
    linarith
  · have e : Wedge.v (a*b) (x+q.step i) = Wedge.v (a*b) x + Wedge.v (a*b) (q.step i) := by
      unfold Wedge.v
      rw [radial_add,u_add]; ring
    rw [e]
    rcases hf₃ with h'|h'
    · exact add_nonneg hv h'
    unfold side at h'
    linarith [uv (a*b) x]
  rw [radial_add]
  linarith

theorem all_inside (l : ℝ) : ∃ B : ℝ, ∀ s : ℝ, B ≤ s →
    ∀ i, (q.arrows s l).send i '' (q.arrows s l).cell i ⊆ K (a*b) s := by
  obtain ⟨m,hm⟩ := (finite_range (q.size l)).bddAbove
  refine ⟨2*m,?_⟩
  rintro s hs i _ ⟨x,hx,rfl⟩
  have hi : q.size l i ≤ m := hm (mem_range_self i)
  exact q.mapped (by linarith) hx

end RegularDissection.Blocks.Steps.Picks.Lines
