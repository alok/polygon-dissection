import RegularDissection.Rim

/-! Two forward directions in each chart. One exceptional chart may need
a third, backward, step in a thin middle band. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Blocks.Steps
open Wedge
variable {a b : ℕ} [NeZero a] [NeZero b] {D : Steps a b}

structure Picks (D : Steps a b) where
  L : Fin b → Plane
  R : Fin b → Plane
  left : ∀ j, D.Link j (j+1) (move (L j))
  right : ∀ j, D.Link j (j+1) (move (R j))
  low : ∀ j, 0 ≤ Wedge.v (a*b) (L j)
  high : ∀ j, 0 ≤ u (a*b) (R j)
  fallL : ∀ j, radial (a*b) (L j) ≤ 0
  fallR : ∀ j, radial (a*b) (R j) ≤ 0
  strict : ∃ j, radial (a*b) (L j) < 0 ∧ radial (a*b) (R j) < 0
  unique : ∀ i j, radial (a*b) (L i) = radial (a*b) (R i) →
    radial (a*b) (L j) = radial (a*b) (R j) → i = j
  back : ∀ j, ∃ w, D.Link j (j-1) (move w) ∧ radial (a*b) w < 0

def component (n : ℕ) (t : ℝ) (x : Plane) := u n x + t * radial n x

namespace Picks
variable (p : Picks D)

def gap (j : Fin b) (t : ℝ) :=
  component (a*b) t (p.L j) - component (a*b) t (p.R j)

structure Lines where
  e : Fin b
  w : Plane
  back : D.Link e (e-1) (move w)
  fall : radial (a*b) w < 0
  width : ℝ
  slope : Fin b → ℝ
  nonneg : 0 ≤ width
  space : ∀ j, j ≠ e → width ≤ p.gap j (slope j)
  close : 0 ≤ width + p.gap e (slope e)
  parallel : 0 < width → slope e = slope (e-1-1)

theorem not_two (hb : 3 ≤ b) (j : Fin b) : j-1-1 ≠ j := by
  intro h
  have h₁ : (1 : Fin b)+1 = 0 := by
    apply add_left_cancel (a := j-1-1)
    rw [← add_assoc,sub_add_cancel,sub_add_cancel,add_zero,h]
  have hv := congrArg Fin.val h₁
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < b by omega),
    Nat.mod_eq_of_lt (show 1+1 < b by omega),Fin.val_zero] at hv
  omega

theorem lines : Nonempty p.Lines := by
  classical
  let z (i : Fin b) := radial (a*b) (p.L i) = radial (a*b) (p.R i)
  have h : ∃ e, ∀ j, j ≠ e → ¬z j := by
    by_cases he : ∃ i, z i
    · obtain ⟨e,he⟩ := he
      exact ⟨e,fun j hj hz => hj (p.unique j e hz he)⟩
    exact ⟨0,fun j _ hz => he ⟨j,hz⟩⟩
  obtain ⟨e,he⟩ := h
  obtain ⟨w,hw,hf⟩ := p.back e
  let B := if z e then max 0 (u (a*b) (p.R e) - u (a*b) (p.L e)) else 0
  let t (i : Fin b) := (B-u (a*b) (p.L i)+u (a*b) (p.R i)) /
    (radial (a*b) (p.L i) - radial (a*b) (p.R i))
  let f (i : Fin b) := if z i then t (e-1-1) else t i
  have ht (i) (hi : ¬z i) : p.gap i (f i) = B := by
    have hn : radial (a*b) (p.L i) - radial (a*b) (p.R i) ≠ 0 := sub_ne_zero.mpr hi
    simp only [gap,component,f,ite_eq_right hi]
    have ht : t i * (radial (a*b) (p.L i) - radial (a*b) (p.R i)) =
        B-u (a*b) (p.L i)+u (a*b) (p.R i) := div_mul_cancel₀ _ hn
    linarith
  have hB : 0 ≤ B := by unfold B; split; exact le_max_left _ _; exact le_rfl
  refine ⟨e,w,hw,hf,B,f,hB,fun j hj => (ht j (he j hj)).ge,?_,?_⟩
  · by_cases hz : z e
    · have hn : u (a*b) (p.R e) - u (a*b) (p.L e) ≤ B := by
        unfold B; rw [ite_eq_left hz]; exact le_max_right _ _
      unfold z at hz
      simp only [gap,component,hz]
      linarith
    rw [ht e hz]
    linarith
  intro hb
  have hz : z e := by
    by_contra hn
    simp only [B,ite_eq_right hn,lt_self_iff_false] at hb
  simp only [f,ite_eq_left hz,ite_eq_right (he _ (not_two D.layers e))]

end Picks
end RegularDissection.Blocks.Steps
