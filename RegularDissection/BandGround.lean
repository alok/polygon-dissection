import RegularDissection.BandBase

/-! Constant and affine lower sets, and the effect of appending a list
of columns on either end. -/
noncomputable section
open Set
namespace RegularDissection.Bands

def slideX (t : ℝ) (A : Set XY) := {p : XY | (p.1-t,p.2) ∈ A}

theorem ground_ramp (a c : ℝ) (n : ℕ) : agree 0 n (ground (ramp a c n)) (tilted a c) := by
  intro z hz
  obtain ⟨i,hi,p,hp,j,rfl⟩ := cell_repr hz
  have hl : i < (ramp a c n).length := by simpa using hi
  rw [mem_ground hl hp,roof,entry,List.getElem?_eq_getElem hl,Option.getD_some]
  simp only [ramp,List.getElem_ofFn,incline_at _ _ _ hp]
  rw [show j < -⌊slope a c i p⌋ ↔ ⌊slope a c i p⌋ < -j by omega,Int.floor_lt]
  simp only [tilted,mem_ofPred_eq,slope,cell,vec,Prod.fst_add,Prod.snd_add,
    Int.cast_natCast,Int.cast_neg]
  constructor <;> intro h <;> linarith

theorem ground_flat (n : ℕ) : agree 0 n (ground (level n)) flat := by
  intro z hz
  obtain ⟨i,hi,p,hp,j,rfl⟩ := cell_repr hz
  have hl : i < (level n).length := by simpa using hi
  rw [mem_ground hl hp,roof,level,entry_replicate _ hi,Glyph.zero_val]
  simp only [flat,tilted,mem_ofPred_eq,zero_mul,zero_add,cell,vec,Prod.snd_add]
  constructor
  · intro h
    have hj : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith [hp.2.2]
  intro h
  exact_mod_cast (show (j:ℝ) < 0 by linarith [hp.2.1])

theorem ground_left (u v : List Glyph) :
    agree 0 u.length (ground (u++v)) (ground u) := by
  intro z hz
  obtain ⟨i,hi,p,hp,j,rfl⟩ := cell_repr hz
  have hl : i < (u++v).length := by rw [List.length_append]; omega
  rw [mem_ground hl hp,mem_ground hi hp,roof,roof,entry_left hi]

theorem ground_right (u v : List Glyph) :
    agree u.length (↑u.length+↑v.length) (ground (u++v)) (slideX u.length (ground v)) := by
  intro z hz
  have hh : (z.1-u.length,z.2) ∈ zone 0 v.length := by
    obtain ⟨h₁,h₂⟩ := hz
    exact ⟨sub_nonneg.mpr h₁,by dsimp only; linarith⟩
  obtain ⟨i,hi,p,hp,j,hc⟩ := cell_repr hh
  have he : z = cell (u.length+i) p j := by
    rw [← cell_move,← hc]
    ext <;> simp [vec]
  change z ∈ ground (u++v) ↔ (z.1-u.length,z.2) ∈ ground v
  have hl : u.length+i < (u++v).length := by rw [List.length_append]; omega
  rw [hc,he,mem_ground hl hp,mem_ground hi hp,roof,roof,entry_right]

theorem slide_agree {l r : ℝ} {A B : Set XY} (h : agree 0 r A B) :
    agree l (l+r) (slideX l A) (slideX l B) := by
  rintro p ⟨hp,ht⟩
  exact h (p.1-l,p.2) ⟨sub_nonneg.mpr hp,by dsimp only; linarith⟩

end RegularDissection.Bands
