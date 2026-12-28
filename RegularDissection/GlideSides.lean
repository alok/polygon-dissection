import RegularDissection.Basic

/-! Oppositely oriented copies of one path.  The two ends travel
on two lines and interchange their roles after every step. -/
namespace RegularDissection.Glide
open Finset
variable {α : Type*} {G : α → α} {x y : ℕ → α} {E : α → α → ℤ}

/-- Signed contribution from the two straight sides of one copy. -/
theorem side_step (hx : ∀ i, G (y i) = x (i+1)) (hy : ∀ i, G (x i) = y (i+1))
    (he : ∀ u v, E u v = -E v u) (i : ℕ) :
    (-1:ℤ)^i * (E (G^[i+1] (y 0)) (G^[i] (x 0)) +
      E (G^[i] (y 0)) (G^[i+1] (x 0))) =
    E (x (i+1)) (x i) + E (y i) (y (i+1)) := by
  have h : (G^[i] (x 0) = x i ∧ G^[i] (y 0) = y i ∧ (-1:ℤ)^i = 1) ∨
      (G^[i] (x 0) = y i ∧ G^[i] (y 0) = x i ∧ (-1:ℤ)^i = -1) := by
    induction i with
    | zero => exact Or.inl ⟨rfl,rfl,rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
      rcases ih with ⟨u,v,w⟩|⟨u,v,w⟩
      · exact Or.inr (by simp only [u,v,w,hx,hy,one_mul,and_self])
      · exact Or.inl (by simp only [u,v,w,hx,hy,neg_mul_neg,one_mul,and_self])
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  rcases h with ⟨u,v,w⟩|⟨u,v,w⟩
  · rw [u,v,w,hx,hy,one_mul]
  · rw [u,v,w,hx,hy,he (y (i+1)) (y i),he (x i) (x (i+1))]
    ring

/-- Only collinear additivity on each line is needed. The two long paths
cancel, including any self-intersections they might have. -/
theorem side_sum (hx : ∀ i, G (y i) = x (i+1)) (hy : ∀ i, G (x i) = y (i+1))
    (he : ∀ u v, E u v = -E v u)
    (ha : ∀ i, E (x (i+1)) (x i) + E (x i) (x 0) = E (x (i+1)) (x 0))
    (hb : ∀ i, E (y 0) (y i) + E (y i) (y (i+1)) = E (y 0) (y (i+1)))
    (D : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ range m, (-1:ℤ)^i * (D i + D (i+1) +
      (E (G^[i+1] (y 0)) (G^[i] (x 0)) + E (G^[i] (y 0)) (G^[i+1] (x 0)))) =
      D 0 - (-1:ℤ)^m * D m + E (x m) (x 0) + E (y 0) (y m) := by
  induction m with
  | zero =>
    have h (u : α) : E u u = 0 := by have := he u u; omega
    simp [h]
  | succ j ih =>
    rw [sum_range_succ,ih,mul_add,side_step hx hy he j,pow_succ,← ha j,← hb j]
    ring

end RegularDissection.Glide
