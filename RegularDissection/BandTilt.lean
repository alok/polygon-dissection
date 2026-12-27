import RegularDissection.BandFollow

/-! Every allowed direction can be used in the list calculus. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {v : XY} {D : Set XY}

namespace Track
variable (T : Track m v)

theorem cover_tip (h g : ℤ) {p : XY} (hp : p ∈ T.patch) {j : ℤ}
    (hl : h ≤ j) (hu : j < stop m h g) (k : Fin m) :
    cell 0 p j + k.val • v ∈ slab (T.row h).length (roof (T.row h))
      (nextRoof m (T.row h) (T.row g)) := by
  rw [T.follow,mem_slab (T.inside k (T.tip_mem hp k)),row_len,nextRoof,
    T.roof_tip hp k h,T.roof_tip hp k g,stop_plus]
  exact ⟨T.col_lt k,by omega,by omega⟩

theorem find_tip (h g : ℤ) {z : XY}
    (hz : z ∈ slab (T.row h).length (roof (T.row h)) (nextRoof m (T.row h) (T.row g))) :
    ∃ q ∈ T.baseCells h g, ∃ k : Fin m, q + k.val • v = z := by
  obtain ⟨i,hi,p,hp,j,⟨hl,hu⟩,rfl⟩ := hz
  rw [row_len] at hi
  have ha : ∃ k : Fin m, T.col k = i ∧ p ∈ T.area k := by
    by_contra! hn
    rw [T.roof_row hi,T.band_out h hn] at hl
    rw [nextRoof,T.roof_row hi,T.roof_row hi,T.band_out h hn,T.band_out g hn] at hu
    simp only [stop,sub_zero,Int.zero_emod,add_zero] at hu
    omega
  obtain ⟨k,rfl,q,hq,rfl⟩ := ha
  change roof _ (T.col k) (T.tip k q) ≤ j at hl
  change j < nextRoof _ _ _ (T.col k) (T.tip k q) at hu
  rw [T.roof_tip hq k] at hl
  rw [nextRoof,T.roof_tip hq k,T.roof_tip hq k,stop_plus] at hu
  refine ⟨cell 0 q (j-T.ht k),T.base_mem.mpr ⟨q,hq,_,by omega,by omega,rfl⟩,k,?_⟩
  rw [T.follow,show T.ht k + (j-T.ht k) = j by omega]
  rfl

theorem change_height (hd : north ∈ D) (hv : v ∈ D) (h g : ℤ) :
    Up m D (T.row h) (T.row g) := by
  refine Up.short hd (by simp) (.bar hv (T.base_shape h g) ?_ (fun _ => T.find_tip h g) ?_)
  · intro z hz k
    obtain ⟨p,hp,j,hl,hu,rfl⟩ := T.base_mem.mp hz
    exact T.cover_tip h g hp hl hu k
  intro p hp q hq k l he
  obtain ⟨x,hx,s,_,_,rfl⟩ := T.base_mem.mp hp
  obtain ⟨y,hy,t,_,_,rfl⟩ := T.base_mem.mp hq
  exact T.unique_copy hx hy s t k l he

end Track

theorem physical_accepts (hd : north ∈ D) (he : east ∈ D) (hv : v ∈ D) :
    (physical m hd he).accepts v :=
  fun T h g => ⟨T.change_height hd hv h g,T.change_height hd hv g h⟩

end RegularDissection.Bands
