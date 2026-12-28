import RegularDissection.GlideBorder

/-! One annular layer in the coordinates of the question. -/
noncomputable section
open Function Finset
namespace RegularDissection.Glide
variable {r : ℂ} {D : Path ℂ} {E : ℂ → ℂ → ℤ}

def addAt (j : ℕ) (z : ℂ) := j+z
def length (j s : ℕ) := (2*j+1)*(2*s+1)

theorem length_odd (j s : ℕ) : Odd (length j s) :=
  ⟨j*(2*s+1)+s,by unfold length; ring⟩

theorem layer_end (hr : r * star r = 1) (j s : ℕ) (z : ℂ) :
    addAt j ((step r (amount s))^[length j s] z) =
      turn r (addAt j (mirror z)) := by
  have h : (((j*(2*s+1):ℕ):ℝ)*(2*amount s-1)) = -(j:ℝ) := by
    unfold amount
    push_cast
    field_simp
    ring
  rw [show length j s = 2*(j*(2*s+1)) + (2*s+1) by unfold length; ring,
    iterate_add_apply,last_step hr,pair_steps hr,h]
  simp only [addAt,turn,comp_apply,Complex.ofReal_neg,Complex.ofReal_natCast]
  ring

theorem along_add (hl : ∀ a w, Along E a w) (a w : ℂ) (j : ℕ) :
    Along (pull (addAt j) E) a w := by
  have h (z : ℂ) (hz : OnLine a w z) : OnLine (addAt j a) w (addAt j z) := by
    obtain ⟨t,rfl⟩ := hz
    exact ⟨t, by unfold addAt; ring⟩
  intro p q v hp hq hv
  exact hl _ _ _ _ _ (h _ hp) (h _ hq) (h _ hv)

theorem odd_chain (hr : r * star r = 1) (u : ℝ) {k : ℕ} (hk : Odd k)
    (D : Path ℂ) (he : ∀ u v, E u v = -E v u) (hl : ∀ a w, Along E a w) :
    let G := step r u
    ∑ i ∈ range k, (-1:ℤ)^i * border D G 1 0 (pull (G^[i]) E) =
      D E + D (pull (G^[k]) E) + E (G^[k] 0) 1 + E 0 (G^[k] 1) := by
  let G := step r u
  let X := fun i => (points G i).1
  let Y := fun i => (points G i).2
  have hx (i) : G (Y i) = X (i+1) := rfl
  have hy (i) : G (X i) = Y (i+1) := rfl
  have hm := points_line hr u
  have h := side_sum hx hy he
    (fun i => hl _ _ _ _ _ (hm (i+1)).1 (hm i).1 (hm 0).1)
    (fun i => hl _ _ _ _ _ (hm 0).2 (hm i).2 (hm (i+1)).2)
    (fun i => D (pull (G^[i]) E)) k
  have hp : points G k = (G^[k] 0,G^[k] 1) := by
    obtain ⟨s,rfl⟩ := hk
    exact odd_points G s
  have hs : (-1:ℤ)^k = -1 := hk.neg_one_pow
  rw [hs,neg_one_mul,sub_neg_eq_add,show X k = G^[k] 0 from congrArg Prod.fst hp,
    show Y k = G^[k] 1 from congrArg Prod.snd hp] at h
  exact h

end RegularDissection.Glide
