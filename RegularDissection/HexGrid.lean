import RegularDissection.MirrorCover
import RegularDissection.HexSet

noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.MirrorRows

theorem scaled {m : ℝ} (hm : 0 < m) {u v : Plane} (hd : 0 < planeDet u v) :
    band (m • u) (m • v) = (Grid.oblique hd).region (zone (-m) m m) := by
  let G := Grid.oblique hd
  have ht (x y : ℝ) : x/m ∈ Icc (-1:ℝ) 1 ∧ y/m ∈ Icc (-1:ℝ) 1 ∧
      x/m-y/m ∈ Icc (-1:ℝ) 1 ↔ zone (-m) m m x y := by
    simp only [mem_Icc,← sub_div,le_div_iff₀ hm,div_le_iff₀ hm,neg_one_mul,one_mul,zone]
    grind
  ext z
  change (∃ x y : ℝ, x ∈ Icc (-1:ℝ) 1 ∧ y ∈ Icc (-1:ℝ) 1 ∧ x-y ∈ Icc (-1:ℝ) 1 ∧
    x • (m • u) + y • (m • v) = z) ↔ zone (-m) m m (G.p z) (G.q z)
  constructor
  · rintro ⟨x,y,hx,hy,hxy,rfl⟩
    rw [smul_smul,smul_smul]
    have he := Grid.components hd (x*m) (y*m)
    rw [show G.p _ = _ from he.1,show G.q _ = _ from he.2,← ht,
      mul_div_cancel_right₀ _ hm.ne',mul_div_cancel_right₀ _ hm.ne']
    exact ⟨hx,hy,hxy⟩
  intro h
  obtain ⟨hx,hy,hxy⟩ := (ht _ _).mpr h
  refine ⟨_,_,hx,hy,hxy,?_⟩
  rw [smul_smul,smul_smul,div_mul_cancel₀ _ hm.ne',div_mul_cancel₀ _ hm.ne']
  exact Grid.represent hd z

end RegularDissection.MirrorRows
