import RegularDissection.BandJoin

/-! A rise is a genuine paving between the specified profiles. The
height shift is common to every column, and may be increased later. -/
noncomputable section
open Set
namespace RegularDissection.Bands

structure Rise (m : ℕ) (D : Set XY) (u v : List Glyph) (r : ℤ) : Prop where
  size : u.length = v.length
  step : (m : ℤ) ∣ r
  le : roofLE u.length (roof u) (liftBy (roof v) r)
  paved : Paved m D (slab u.length (roof u) (liftBy (roof v) r))

def Up (m : ℕ) (D : Set XY) (u v : List Glyph) : Prop := ∃ r, Rise m D u v r

variable {m : ℕ} {D : Set XY} {u v x y : List Glyph} {r s : ℤ}

theorem Rise.refl (m : ℕ) (D : Set XY) (u : List Glyph) : Rise m D u u 0 := by
  have he : liftBy (roof u) 0 = roof u := by funext i p; exact add_zero _
  refine ⟨rfl,dvd_zero _,?_,?_⟩
  · rw [he]
    exact fun _ _ _ _ => le_rfl
  rw [he,slab_same]
  exact .empty

theorem Rise.trans (hu : Rise m D u v r) (hv : Rise m D v x s) :
    Rise m D u x (s+r) := by
  have he : liftBy (liftBy (roof x) s) r = liftBy (roof x) (s+r) := by
    funext i p; exact add_assoc _ _ _
  have hl : roofLE u.length (liftBy (roof v) r) (liftBy (roof x) (s+r)) := by
    rw [← he, hu.size]
    exact fun i hi p hp => add_le_add_left (hv.le i hi p hp) _
  refine ⟨hu.size.trans hv.size,dvd_add hv.step hu.step,
    fun i hi p hp => (hu.le i hi p hp).trans (hl i hi p hp),?_⟩
  refine hu.paved.stack ?_ hu.le hl
  rw [hu.size,← he]
  exact hv.paved.raise r

theorem Rise.append (hu : Rise m D u v r) (hx : Rise m D x y r) :
    Rise m D (u++x) (v++y) r := by
  have hl (i : ℕ) (hi : i < u.length) :
      roof (u++x) i = roof u i ∧ liftBy (roof (v++y)) r i = liftBy (roof v) r i := by
    have hj : i < v.length := hu.size ▸ hi
    constructor
    · funext p; simp only [roof,entry_left hi]
    funext p; simp only [roof,liftBy,entry_left hj]
  have hr (i : ℕ) :
      roof (u++x) (u.length+i) = roof x i ∧
      liftBy (roof (v++y)) r (u.length+i) = liftBy (roof y) r i := by
    constructor
    · funext p; simp only [roof,entry_right]
    funext p; simp only [roof,liftBy,hu.size,entry_right]
  refine ⟨by simp only [List.length_append,hu.size,hx.size],hu.step,?_,?_⟩
  · rw [List.length_append]
    intro i hi p hp
    by_cases ht : i < u.length
    · rw [(hl i ht).1,(hl i ht).2]
      exact hu.le i ht p hp
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht)
    rw [(hr a).1,(hr a).2]
    exact hx.le a (by omega) p hp
  rw [List.length_append]
  exact hu.paved.join hx.paved hl (fun i _ => hr i)

variable [NeZero m]

theorem Rise.straight (hd : north ∈ D) (u : List Glyph) (hr : 0 ≤ r) (hs : (m : ℤ) ∣ r) :
    Rise m D u u r := by
  refine ⟨rfl,hs,fun _ _ _ _ => le_add_of_nonneg_right hr,?_⟩
  exact Paved.vertical hd (entry u) (entry u) (fun a _ => a) (fun a _ => a+r)
    (fun _ _ _ _ => Int.left_modEq_add_iff.mpr hs)

theorem Rise.enlarge (hu : Rise m D u v r) (hd : north ∈ D) (hle : r ≤ s)
    (hs : (m : ℤ) ∣ s) : Rise m D u v s := by
  simpa using hu.trans (Rise.straight hd v (sub_nonneg.mpr hle) (dvd_sub hs hu.step))

theorem Up.append (hu : Up m D u v) (hx : Up m D x y) (hd : north ∈ D) :
    Up m D (u++x) (v++y) := by
  obtain ⟨r,hr⟩ := hu
  obtain ⟨s,hs⟩ := hx
  rcases le_total r s with h|h
  · exact ⟨s,(hr.enlarge hd h hs.step).append hs⟩
  exact ⟨r,hr.append (hs.enlarge hd h hr.step)⟩

end RegularDissection.Bands
