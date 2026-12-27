import RegularDissection.BandRise

/-! It suffices to place the first incomplete vertical period. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {D : Set XY} {u v : List Glyph}

def stop (m : ℕ) (x y : ℤ) := x + (y-x) % (m : ℤ)
def nextRoof (m : ℕ) (u v : List Glyph) : Roof :=
  fun i p => stop m (roof u i p) (roof v i p)

omit [NeZero m] in
theorem stop_mod (x y : ℤ) : stop m x y ≡ y [ZMOD m] := by
  have h := (Int.mod_modEq (y-x) m).add_left x
  rwa [show x + (y-x) = y by omega] at h

theorem Up.short (hd : north ∈ D) (hsize : u.length = v.length)
    (hf : Paved m D (slab u.length (roof u) (nextRoof m u v))) : Up m D u v := by
  obtain ⟨b,hb⟩ := roof_bound u v
  let r : ℤ := (m:ℤ) * (|b|+1)
  have hs : (m:ℤ) ∣ r := dvd_mul_right _ _
  have ha : b+m ≤ r := by
    have hp : (1:ℤ) ≤ m := int_pos
    have := mul_le_mul_of_nonneg_right hp (abs_nonneg b)
    unfold r
    nlinarith [le_abs_self b]
  have h₁ : roofLE u.length (roof u) (nextRoof m u v) := by
    intro i _ p _
    exact le_add_of_nonneg_right (Int.emod_nonneg _ int_pos.ne')
  have h₂ : roofLE u.length (nextRoof m u v) (liftBy (roof v) r) := by
    intro i hi p _
    have hl := hb i hi p
    have ht := Int.emod_lt_of_pos (roof v i p - roof u i p) (int_pos (m := m))
    unfold nextRoof stop liftBy
    omega
  have hv : Paved m D (slab u.length (nextRoof m u v) (liftBy (roof v) r)) := by
    refine Paved.vertical hd (entry u) (entry v) (stop m) (fun _ y => y+r) ?_
    exact fun _ _ _ _ => (stop_mod _ _).trans (Int.left_modEq_add_iff.mpr hs)
  exact ⟨r,hsize,hs,fun i hi p hp => (h₁ i hi p hp).trans (h₂ i hi p hp),
    hf.stack hv h₁ h₂⟩

theorem Up.periodic (hd : north ∈ D) (hsize : u.length = v.length)
    (he : ∀ i < u.length, ∀ p ∈ unit, roof u i p ≡ roof v i p [ZMOD m]) :
    Up m D u v := by
  apply Up.short hd hsize
  have h : slab u.length (roof u) (nextRoof m u v) = slab u.length (roof u) (roof u) := by
    refine slab_congr (fun _ _ _ _ => rfl) ?_
    intro i hi p hp
    have hz := Int.emod_eq_zero_of_dvd (Int.modEq_iff_dvd.mp (he i hi p hp))
    rw [nextRoof,stop,hz,add_zero]
  rw [h,slab_same]
  exact .empty

end RegularDissection.Bands
