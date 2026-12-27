import RegularDissection.LayerDrop
import RegularDissection.StripBounds

/-! A finite choice of steps at one scale gives rings of any width. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Blocks.Steps
variable {a b N : ℕ} [NeZero a] [NeZero b] {D : Steps a b}

theorem Picks.rings (p : D.Picks) : D.Rings := by
  intro l hl
  obtain ⟨q⟩ := p.lines
  obtain ⟨B,hB⟩ := q.all_inside l
  obtain ⟨k,hk⟩ := exists_nat_gt (max (B/(4*l)) 0)
  obtain ⟨hb,h₁⟩ := max_lt_iff.mp hk
  have hs : B ≤ 4*l*k := by
    rw [mul_comm]; exact ((div_lt_iff₀ (by positivity)).mp hb).le
  have hk' : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast h₁)
  have h : D.Rim (4*l*k) l (q.arrows (4*l*k) l) :=
    ⟨q.linked _ _,q.single _ _,q.injective _ _,fun _ _ hx => hx.1,
      hB _ hs,q.fill _ _,q.descent _ _⟩
  have h₂ : 1 ≤ (k:ℝ) := by exact_mod_cast hk'
  exact ⟨k,hk',h.collar (by positivity) (by nlinarith)⟩

theorem Picks.dissection (p : D.Picks) (hN : 0 < N) (hv : D.VertexPeriod N) :
    CanDissect (a*b) (4*a) := D.from_collar hN hv p.rings

end RegularDissection.Blocks.Steps
