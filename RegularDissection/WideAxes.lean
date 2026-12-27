import RegularDissection.WideAngle
import RegularDissection.WidePull

/-! All three trapezoids use the same scale and the same family of
motions. The additive origins do not affect the available steps. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Bands.Chart
variable {n : ℕ} {A : Plane} {v : XY} (F : Chart)

def move (x y : ℝ) : Chart where
  point z := ((F z).1-x,(F z).2-y)
  first := F.first.sub (.const x)
  second := F.second.sub (.const y)

def flip : Chart where
  point z := ((F z).2,(F z).1)
  first := F.second
  second := F.first

def third (d : ℝ) : Chart where
  point z := (0-((F z).1+(F z).2),d*(F z).2)
  first := (Coordinate.const 0).sub (F.first.add F.second)
  second := F.second.scale d

def zoom (c : ℝ) : Chart where
  point z := (c*(F z).1,c*(F z).2)
  first := F.first.scale c
  second := F.second.scale c

theorem allowed_neg (h : v ∈ F.allowed n A) : -v ∈ F.allowed n A := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨_,hu.neg,F.step_neg u⟩

theorem move_allowed (n : ℕ) (A : Plane) (x y : ℝ) :
    (F.move x y).allowed n A = F.allowed n A := by
  have he : (F.move x y).step = F.step := by
    funext u
    ext <;> simp [step,move]
  rw [allowed,allowed,he]

theorem flip_allowed (h : v ∈ F.allowed n A) : (v.2,v.1) ∈ F.flip.allowed n A := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u,hu,rfl⟩

theorem third_allowed (d : ℝ) (h : v ∈ F.allowed n A) :
    (-(v.1+v.2),d*v.2) ∈ (F.third d).allowed n A := by
  obtain ⟨u,hu,rfl⟩ := h
  refine ⟨u,hu,?_⟩
  ext <;> simp [step,third] <;> ring

theorem zoom_allowed (n : ℕ) (A : Plane) {c : ℝ} (hc : 0 < c) :
    (F.zoom c).allowed n (c⁻¹ • A) = F.allowed n A := by
  have he (u : Plane) : (F.zoom c).step u = F.step (c • u) := by
    rw [F.step_smul]
    ext <;> simp [step,zoom] <;> ring
  ext d
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,by simpa [smul_smul,hc.ne'] using hu.scale c,(he u).symm⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨_,hu.scale c⁻¹,by rw [he,smul_smul,mul_inv_cancel₀ hc.ne',one_smul]⟩

end RegularDissection.Bands.Chart
