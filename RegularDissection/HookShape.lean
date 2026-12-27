import RegularDissection.HookWidth

noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Hex

theorem hook_shape (G : Grid) : slice G 1 =ᶠ[residual Plane] tiles G hook := by
  filter_upwards [regular_points G] with x hx
  have h₀ := hx.2.2 (0:ℤ)
  have h₁ := hx.2.2 (-1:ℤ)
  simp only [coords,Int.cast_zero,Int.cast_neg,Int.cast_one] at h₀ h₁
  have ha : ⌊G.p x⌋ = 0 ↔ 0 ≤ G.p x ∧ G.p x < 1 := by
    rw [Int.floor_eq_iff]; norm_num
  have hb : 0 ≤ ⌊G.q x-G.p x⌋ ∧ ⌊G.q x-G.p x⌋ < 2 ↔ long G x := by
    rw [Int.le_floor,Int.floor_lt]; norm_num [long]
  have hc : ⌊G.q x-G.p x⌋ = -1 ↔ short G x := by
    rw [Int.floor_eq_iff]; norm_num [short]
  have hd : ⌊-G.q x⌋ = -1 ↔ 0 ≤ G.q x ∧ G.q x < 1 := by
    rw [Int.floor_eq_iff]
    norm_num
    grind
  rw [read hx,hook_count (picked hx),slice,one_mul,one_mul]
  symm
  apply split_bit
  · simp only [small,pick,coords,ha,hb,hc,hd]
    tauto
  unfold short long
  grind

end RegularDissection.Hex

namespace RegularDissection
open Unified
variable {I J : Type*} [Fintype I] [Fintype J]

theorem total_product (F : I → Motion) (T : J → Motion) (p : Weight) :
    total (fun ij : I × J => (T ij.2).trans (F ij.1)) p = total F (total T p) := by
  funext x
  rw [total,Fintype.sum_prod_type]
  rfl

theorem weighted_refine {F : I → Motion} {T : J → Motion} {p q : Weight} {U : Set Plane}
    (hu : IsCompact U) (hc : closure (interior U) = U) (hne : (interior U).Nonempty)
    (hp : HasRule p) (h₁ : total T p =ᶠ[residual Plane] q)
    (h₂ : total F q =ᶠ[residual Plane] mark U) :
    ∃ Q, Dissects U Q (fun ij : I × J => (T ij.2).trans (F ij.1)) := by
  refine ⟨_,weighted_dissection hu hc hne hp ?_⟩
  rw [total_product]
  exact (total_congr _ h₁).trans h₂

end RegularDissection
