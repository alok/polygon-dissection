import RegularDissection.BandParallel

/-! The minimum height is fixed once, before choosing the actual size
of a trapezoid. The final cap may have any real thickness when v.x=1. -/
noncomputable section
open Set
namespace RegularDissection.Bands

def wedge (a c w : ℝ) := {p : XY | p ∈ zone 0 w ∧ 0 ≤ p.2 ∧ a*p.1+p.2 < c}

theorem wedge_eq (a c w : ℝ) : wedge a c w = band 0 w flat (tilted a 0) c := by
  ext p
  simp only [wedge,band,flat,tilted,down,mem_ofPred_eq,zero_mul,zero_add,not_lt]
  rw [← add_sub_assoc,sub_neg]

variable {m : ℕ} [NeZero m] {D : Set XY} {v : XY} {a : ℝ}

theorem Directions.tall (h : Directions m D v a) :
    ∃ k : ℕ, 0 < k ∧ ∃ H : ℝ, ∀ c : ℝ, H ≤ c →
      (v.1 = 1 ∨ ∃ j : ℕ, c = (m:ℝ)*j) → Paved m D (wedge a c (↑m*↑k)) := by
  obtain ⟨k,hk,N,hN⟩ := h.unpadded
  refine ⟨k,hk,↑m*↑N,?_⟩
  intro c hc he
  rw [wedge_eq]
  rcases he with hv|⟨j,rfl⟩
  · have hu := (hN N le_rfl).trans (parallel_many m h.slope_mem hv h.dir
      (sub_nonneg.mpr hc) k)
    rw [show (m:ℝ)*N+(c-m*N)=c by ring] at hu
    exact hu.paved
  have hm : (0:ℝ) < m := by exact_mod_cast (NeZero.pos m)
  have hj : (N:ℝ) ≤ j := (mul_le_mul_iff_right₀ hm).mp hc
  exact (hN j (by exact_mod_cast hj)).paved

theorem wedge_shift (a c w x : ℝ) : (·+((x,0):XY)) '' wedge a (c-a*x) w =
    {p : XY | p ∈ zone x (x+w) ∧ 0 ≤ p.2 ∧ a*p.1+p.2 < c} := by
  ext p
  constructor
  · rintro ⟨q,⟨⟨hl,hr⟩,hs,ht⟩,rfl⟩
    simp only [mem_ofPred_eq,zone,Prod.fst_add,Prod.snd_add,add_zero]
    exact ⟨⟨by linarith,by linarith⟩,hs,by linarith⟩
  rintro ⟨⟨hl,hr⟩,hs,ht⟩
  refine ⟨(p.1-x,p.2),?_,by ext <;> simp⟩
  simp only [wedge,zone,mem_ofPred_eq]
  exact ⟨⟨by linarith,by linarith⟩,hs,by linarith⟩

end RegularDissection.Bands
