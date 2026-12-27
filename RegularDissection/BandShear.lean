import RegularDissection.BandTransport

/-! Use the allowed sloping step as the horizontal axis. All vertical
distances, in particular the common extra height, are preserved. -/
noncomputable section
open Set
namespace RegularDissection.Bands

def axes : Set XY := {north,east}
def shear (b a : ℝ) (p : XY) : XY := (b*p.1,p.2-a*(b*p.1))
def unshear (b a : ℝ) (p : XY) : XY := (p.1/b,p.2+a*p.1)
def sloped (b a : ℝ) (A : Set XY) := unshear b a ⁻¹' A

variable {b a : ℝ} {v : XY} {m : ℕ} {D S A B : Set XY} {l r : ℝ}

theorem unshear_shear (hb : 0 < b) (a : ℝ) (p : XY) :
    unshear b a (shear b a p) = p := by
  ext <;> simp [unshear,shear,hb.ne']

theorem shear_unshear (hb : 0 < b) (a : ℝ) (p : XY) :
    shear b a (unshear b a p) = p := by
  have he : b * (p.1/b) = p.1 := by field_simp
  ext <;> simp [unshear,shear,he]

theorem shape_shear (hb : 0 < b) (a : ℝ) (hs : Shape S) :
    Shape (shear b a '' S) := by
  have he : shear b a '' S = sloped b a S := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      rwa [sloped,mem_preimage,unshear_shear hb]
    exact fun hp => ⟨_,hp,shear_unshear hb _ _⟩
  rw [he]
  have hx : Aff (fun p => p.1/b) := by
    simpa only [div_eq_mul_inv,mul_comm] using Aff.x.scale b⁻¹
  exact hs.comp hx (Aff.y.add (Aff.x.scale a))

theorem Paved.shear (h : Paved m axes S) (hd : north ∈ D) (hv : v ∈ D)
    (hp : 0 < v.1) (ha : a*v.1+v.2=0) : Paved m D (Bands.shear v.1 a '' S) := by
  refine h.map _ (Function.LeftInverse.injective (unshear_shear hp a))
    (fun _ hs => shape_shear hp a hs) ?_
  intro d hmem
  rcases (show d = north ∨ d = east from hmem) with rfl|rfl
  · refine ⟨north,hd,fun p k => ?_⟩
    ext <;> simp [Bands.shear,north]
    ring
  refine ⟨v,hv,fun p k => ?_⟩
  ext <;> simp [Bands.shear,east,nsmul_eq_mul]
  · ring
  linear_combination -(k:ℝ) * ha

theorem Reach.shear (h : Reach m axes l r A B) (hd : north ∈ D) (hv : v ∈ D)
    (hp : 0 < v.1) (ha : a*v.1+v.2=0) :
    Reach m D (v.1*l) (v.1*r) (sloped v.1 a A) (sloped v.1 a B) := by
  refine h.transport (Bands.shear v.1 a) (fun p => ⟨_,shear_unshear hp a p⟩) ?_ ?_
    (fun _ hs => hs.shear hd hv hp ha) ?_ ?_
  · intro p
    simp only [zone,mem_ofPred_eq,Bands.shear,mul_le_mul_iff_right₀ hp,mul_lt_mul_iff_right₀ hp]
  · intro p u
    ext <;> simp [Bands.shear,down]
    ring
  · intro p _
    rw [sloped,mem_preimage,unshear_shear hp]
  intro p _
  rw [sloped,mem_preimage,unshear_shear hp]

theorem sloped_flat (b a : ℝ) : sloped b a flat = tilted a 0 := by
  ext p
  simp [sloped,unshear,flat,tilted,add_comm]

theorem sloped_tilt_zero (b a c : ℝ) : sloped b a (tilted 0 c) = tilted a c := by
  ext p
  simp [sloped,unshear,tilted,add_comm]

end RegularDissection.Bands
