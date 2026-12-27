import RegularDissection.BandShort

/-! If at each fractional position the changes in all m columns agree,
a single horizontal family supplies all incomplete periods. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {D : Set XY} {u v : List Glyph}

def aligned (m : ℕ) (u v : List Glyph) :=
  ∀ p ∈ unit, (∀ i < m, roof u i p = roof v i p) ∨
    ∃ x y, ∀ i < m, roof u i p = x ∧ roof v i p = y

omit [NeZero m] in
theorem aligned.symm (h : aligned m u v) : aligned m v u := by
  intro p hp
  rcases h p hp with he|⟨x,y,hxy⟩
  · exact .inl fun i hi => (he i hi).symm
  exact .inr ⟨y,x,fun i hi => (hxy i hi).symm⟩

theorem Up.horizontal (hd : north ∈ D) (he : east ∈ D) (hu : u.length = m)
    (hv : v.length = m) (h : aligned m u v) : Up m D u v := by
  let P (x y j : ℤ) := x ≤ j ∧ j < stop m x y
  have hf (x y : ℤ) : {j | P x y j}.Finite := finite_Ico _ _
  have ha (i : ℕ) (hi : i < m) (p : XY) (hp : p ∈ unit) (j : ℤ) :
      P (roof u i p) (roof v i p) j ↔ P (roof u 0 p) (roof v 0 p) j := by
    have hm := NeZero.pos m
    rcases h p hp with hh|⟨x,y,hxy⟩
    · simp only [hh i hi,hh 0 hm,P,stop,sub_self,Int.zero_emod,add_zero]
      omega
    rw [(hxy i hi).1,(hxy i hi).2,(hxy 0 hm).1,(hxy 0 hm).2]
  refine Up.short hd (hu.trans hv.symm) ?_
  rw [hu]
  refine .bar he (sample_shape 1 (entry u) (entry v) P hf) ?_ ?_ ?_
  · rintro _ ⟨i,hi,p,hp,j,hj,rfl⟩ k
    obtain rfl : i = 0 := by omega
    rw [cell_east,zero_add]
    exact (mem_slab hp).mpr ⟨k.isLt,(ha k.val k.isLt p hp j).mpr hj⟩
  · rintro _ ⟨i,hi,p,hp,j,hj,rfl⟩
    exact ⟨cell 0 p j,(mem_region hp).mpr ⟨by decide,(ha i hi p hp j).mp hj⟩,
      ⟨i,hi⟩,by rw [cell_east,zero_add]⟩
  · rintro _ ⟨i,hi,p,hp,j,_,rfl⟩ _ ⟨k,hk,q,hq,l,_,rfl⟩ r s heq
    rw [cell_east,cell_east] at heq
    have := (cell_inj hp hq heq).1
    exact Fin.ext (by omega)

end RegularDissection.Bands
