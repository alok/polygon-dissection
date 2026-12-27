import RegularDissection.BandPrefix

/-! A completed slope can temporarily supply any fixed length of flat
boundary. Only the unused suffix needs to be held while it is borrowed. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {D : Set XY} {v : XY} {a p w : ℝ}

def Borrow (m : ℕ) (D : Set XY) (a p w : ℝ) :=
  ∃ F, agree 0 p F flat ∧ Reach m D 0 w (tilted a 0) F ∧ Reach m D 0 w F (tilted a 0) ∧
    Reach m D p w F F

theorem Directions.borrow (h : Directions m D v a) (hp : 0 ≤ p) :
    ∃ L ≥ p, Borrow m D a p L := by
  obtain ⟨n,hn⟩ := exists_nat_ge (p/v.1)
  let u := ramp (-(a*v.1)) 0 n
  obtain ⟨w,_,ha,hb⟩ := prefix_axes m u
  have hu : u.length = n := ramp_len _ _ _
  have hw : p/v.1 ≤ ((u++w).length : ℝ) := hn.trans (by
    rw [← hu]
    exact_mod_cast (by simp : u.length ≤ (u++w).length))
  have hc : p ≤ v.1*n := by rw [mul_comm]; exact (div_le_iff₀ h.pos).mp hn
  have hd : p ≤ v.1*(↑(u++w).length) := by rw [mul_comm]; exact (div_le_iff₀ h.pos).mp hw
  have hr := ha.shear h.north_mem h.slope_mem h.pos h.dir
  have hs := hb.shear h.north_mem h.slope_mem h.pos h.dir
  rw [mul_zero,sloped_flat] at hr hs
  refine ⟨_,hd,_,?_,hr,hs,?_⟩
  · intro z hz
    exact sloped_prefix h.pos a n w z ⟨hz.1,hz.2.trans_le hc⟩
  have hm := (hold_ground m (u++w)).restrict (by simp [axes] : north ∈ axes)
    (div_nonneg hp h.pos.le) (le_refl _)
  have ht := hm.shear h.north_mem h.slope_mem h.pos h.dir
  rwa [show v.1 * (p/v.1) = p by have := h.pos; field_simp] at ht

theorem Borrow.extend {L : ℝ} (h : Borrow m D a p L) (hd : north ∈ D)
    (hp : 0 ≤ p) (hl : p ≤ L) (hw : L ≤ w) : Borrow m D a p w := by
  obtain ⟨F,hF,h₁,h₂,h₃⟩ := h
  have hs := hold_tilt (m := m) hd a 0 L w
  refine ⟨splice L F (tilted a 0),?_,h₁.cut hs (hp.trans hl) hw,
    h₂.done hs (hp.trans hl) hw,h₃.paste hs hl hw⟩
  intro z hz
  have he := agree.left 0 L F (tilted a 0) z ⟨hz.1,hz.2.trans_le hl⟩
  exact he.trans (hF z hz)

end RegularDissection.Bands
