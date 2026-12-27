import RegularDissection.RadialSeeds
import RegularDissection.StarSpread

noncomputable section
open Pentagon Set
open scoped Classical
namespace RegularDissection.Stars
open Radial

def phase (G : Grid) (m : ℤ) (x : Plane) := Int.fract ((m:ℝ)*(G.p x-G.q x))

def seed (G : Grid) (m : ℤ) (s t : ℝ) := mark {x | unitBox (G.p x) (G.q x) ∧
  s ≤ phase G m x ∧ phase G m x < t}

theorem seed_rule (G : Grid) (m : ℤ) (s t : ℝ) : HasRule (seed G m s t) := by
  let f (x : Plane) := (m:ℝ)*(G.p x-G.q x)
  have hf : Coordinate f := (G.first.sub G.second).scale m
  have hr := ((Coordinate.const 0).le G.first).both ((G.first.lt (Coordinate.const 1)).both
    (((Coordinate.const 0).le G.second).both (G.second.lt (Coordinate.const 1))))
  let I := ↥(Icc (-|m|) |m|)
  have test (i : I) : OddFour.Rule fun z =>
      ⌊f (complexToPlane z)⌋ = i.val ∧ s ≤ f (complexToPlane z)-i.val ∧
        f (complexToPlane z)-i.val < t := by
    have hi := ((Coordinate.const (i.val:ℝ)).le hf).both (hf.lt (.const (i.val+1 : ℝ)))
    have hu := hf.sub (.const (i.val:ℝ))
    exact (hi.congr (fun _ => Int.floor_eq_iff.symm)).both
      (((Coordinate.const s).le hu).both (hu.lt (.const t)))
  apply HasRule.mark
  apply (hr.both (OddFour.Rule.some_index test)).congr
  intro z
  let x := complexToPlane z
  change (unitBox (G.p x) (G.q x) ∧ ∃ i : I, ⌊f x⌋ = i.val ∧ s ≤ f x-i.val ∧ f x-i.val < t)
    ↔ unitBox (G.p x) (G.q x) ∧ s ≤ Int.fract (f x) ∧ Int.fract (f x) < t
  constructor
  · rintro ⟨hx,i,hi,h₁,h₂⟩
    exact ⟨hx,by rwa [Int.fract,hi],by rwa [Int.fract,hi]⟩
  · rintro ⟨hx,h₁,h₂⟩
    have hb : |f x| ≤ |(m:ℝ)| := by
      unfold f
      rw [abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      obtain ⟨_,_,_,_⟩ := hx
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hb' : ⌊f x⌋ ∈ Icc (-|m|) |m| := by
      obtain ⟨hl,hu⟩ := abs_le.mp hb
      constructor
      · exact Int.le_floor.mpr (by simpa using hl)
      · simpa only [Int.floor_intCast] using Int.floor_mono (show f x ≤ ((|m|:ℤ):ℝ) by simpa using hu)
    exact ⟨hx,⟨_,hb'⟩,rfl,h₁,h₂⟩

theorem seed_sum {s t u : ℝ} (G : Grid) (m : ℤ) (hs : s ≤ t) (ht : t ≤ u) :
    seed G m s u = seed G m s t + seed G m t u := by
  funext x
  change bit (unitBox (G.p x) (G.q x) ∧ s ≤ phase G m x ∧ phase G m x < u) =
    bit (unitBox (G.p x) (G.q x) ∧ s ≤ phase G m x ∧ phase G m x < t) +
    bit (unitBox (G.p x) (G.q x) ∧ t ≤ phase G m x ∧ phase G m x < u)
  apply split_bit <;> grind

/-- An arithmetic step in a half-open interval that does not cross one. -/
theorem frac_step {u s t v : ℝ} (hs : 0 ≤ s) (ht : t+v ≤ 1)
    (hv : 0 ≤ v) (hu : u ∈ Ico (0:ℝ) 1) :
    (s ≤ Int.fract (u-v) ∧ Int.fract (u-v) < t) ↔ s+v ≤ u ∧ u < t+v := by
  obtain ⟨ha,hb⟩ := hu
  by_cases h : v ≤ u
  · rw [Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  have hv' : v ≤ 1 ∨ t < 0 := by by_cases hi : 0 ≤ t <;> [left; right] <;> linarith
  rcases hv' with h₁|h₁
  · rw [← Int.fract_add_one (u-v),Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    constructor <;> rintro ⟨_,_⟩ <;> exfalso <;> linarith
  constructor <;> rintro ⟨_,_⟩ <;> exfalso <;> linarith [Int.fract_nonneg (u-v)]

end RegularDissection.Stars
