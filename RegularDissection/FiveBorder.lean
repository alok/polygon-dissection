import RegularDissection.FiveGeometry
import RegularDissection.CrossImages

noncomputable section
open Filter Pentagon
open scoped ComplexConjugate
namespace RegularDissection.Glide.Five
variable {r : ℂ} {u : ℝ} {E : ℂ → ℂ → ℤ}

def route (r : ℂ) (u : ℝ) : Path ℂ :=
  fun E => E 1 (A r u) + E (A r u) (B r u) + E (B r u) 0

theorem symmetric (r : ℂ) (u : ℝ) : Reversed (route r u) := by
  have ha : mirror (A r u) = B r u := by
    simp only [mirror,A,B,map_add,map_mul,map_one,map_sub,Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  have hb : mirror (B r u) = A r u := by
    simp only [mirror,A,B,map_mul,map_one,map_sub,Complex.conj_ofReal]
    ring
  intro E he
  simp only [route,pull,ha,hb,show mirror 1 = 0 by simp [mirror],
    show mirror 0 = 1 by simp [mirror]]
  rw [he 0,he (B r u) (A r u),he (A r u) 1]
  ring

theorem three (hr : r * conj r = 1) (u : ℝ)
    (he : ∀ p q, E p q = - E q p) (hl : ∀ a w, Along E a w) :
    -border (route r u) (step r u) 1 0 E =
      loop E (C r u) (B r u) (A r u) + loop E (C r u) (A r u) 1 +
      loop E (C r u) 1 (D r u) := by
  have h₀ : step r u 1 = B r u := by simp [step,mirror,B]
  have h₁ : step r u (A r u) = C r u := by
    simp only [step,mirror,A,C,map_add,map_mul,map_sub,map_one,Complex.conj_ofReal,
      starRingEnd_self_apply]
    ring
  have h₂ : step r u (B r u) = D r u := by
    simp only [step,mirror,B,D,map_mul,map_sub,map_one,Complex.conj_ofReal]
    linear_combination (u:ℂ)*hr
  have h₃ : E (D r u) (step r u 0) + E (step r u 0) 1 = E (D r u) 1 := by
    apply hl r (1-r)
    · exact ⟨2*u,by unfold D; push_cast; ring⟩
    · exact ⟨u,by simp [step,mirror]⟩
    · exact ⟨1,by simp⟩
  simp only [border,route,pull,h₀,h₁,h₂,loop]
  rw [he 0 (B r u),he (B r u) (A r u),he (A r u) 1,he (C r u) (B r u),
    he (D r u) (C r u),he (A r u) (C r u),he 1 (C r u),he 1 (D r u)]
  linarith

end RegularDissection.Glide.Five
