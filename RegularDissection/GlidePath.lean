import RegularDissection.GlideSides

/-! A symmetric path determines a family of boundaries. -/
namespace RegularDissection.Glide
open Finset
variable {α : Type*}

def pull (F : α → α) (E : α → α → ℤ) : α → α → ℤ := fun u v => E (F u) (F v)

abbrev Path (α : Type*) := (α → α → ℤ) → ℤ

def border (D : Path α) (G : α → α) (a b : α) (E : α → α → ℤ) : ℤ :=
  D E + D (pull G E) + (E (G b) a + E b (G a))

theorem reverse_path {D : Path α} {G R S : α → α} {x y : ℕ → α} {m : ℕ}
    (hodd : Odd m) (hg : G^[m] = R ∘ S) (hs : ∀ E, (∀ u v, E u v = -E v u) → D (pull S E) = - D E)
    (hx : ∀ i, G (y i) = x (i+1)) (hy : ∀ i, G (x i) = y (i+1))
    (ha : x m = R (x 0)) (hb : y m = y 0)
    {E : α → α → ℤ} (he : ∀ u v, E u v = -E v u)
    (hu : ∀ i, E (x (i+1)) (x i) + E (x i) (x 0) = E (x (i+1)) (x 0))
    (hv : ∀ i, E (y 0) (y i) + E (y i) (y (i+1)) = E (y 0) (y (i+1))) :
    ∑ i ∈ range m, (-1:ℤ)^i * border D G (x 0) (y 0) (pull (G^[i]) E) =
      D E - D (pull R E) + E (R (x 0)) (x 0) := by
  have h := side_sum hx hy he hu hv (fun i => D (pull (G^[i]) E)) m
  have hm : (-1:ℤ)^m = -1 := hodd.neg_one_pow
  have hd : D (pull (G^[m]) E) = -D (pull R E) := by
    rw [hg]
    exact hs (pull R E) fun u v => he (R u) (R v)
  have h₀ : E (y 0) (y 0) = 0 := by have := he (y 0) (y 0); omega
  rw [hm,hd,ha,hb,h₀] at h
  change _ = D E - _ + _ + 0 at h
  simp only [neg_mul_neg,one_mul,add_zero] at h
  exact h

/-- No endpoint restrictions, parity of the number of rotations,
or subdivision of the two paths enters the rotational cancellation. -/
theorem rotate_sum {R : α → α} (D : Path α) (a : α) (E : α → α → ℤ)
    {n : ℕ} (hn : R^[n] = id) :
    ∑ j ∈ range n, (D (pull (R^[j]) E) - D (pull R (pull (R^[j]) E)) +
      pull (R^[j]) E (R a) a) =
    ∑ j ∈ range n, E (R^[j+1] a) (R^[j] a) := by
  rw [sum_add_distrib]
  have h : ∑ j ∈ range n, (D (pull (R^[j]) E) - D (pull R (pull (R^[j]) E))) =
      0 := by
    have h := sum_range_sub' (fun j => D (pull (R^[j]) E)) n
    rw [hn] at h
    exact h.trans (sub_self _)
  rw [h,zero_add]
  rfl

end RegularDissection.Glide
