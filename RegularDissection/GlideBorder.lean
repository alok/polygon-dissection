import RegularDissection.GlideRails

noncomputable section
open Function Finset
namespace RegularDissection.Glide
variable {r : ℂ} {D : Path ℂ} {E : ℂ → ℂ → ℤ}

def Reversed (D : Path ℂ) :=
  ∀ E, (∀ u v, E u v = -E v u) → D (pull mirror E) = -D E

theorem sum_step (hr : r * star r = 1) (s : ℕ) (hs : Reversed D)
    (he : ∀ u v, E u v = -E v u) (hu : Along E 1 (1-r)) (hv : Along E 0 (1-r)) :
    ∑ i ∈ range (2*s+1), (-1:ℤ)^i * border D (step r (amount s)) 1 0
      (pull ((step r (amount s))^[i]) E) =
      D E - D (pull (turn r) E) + E r 1 := by
  let G := step r (amount s)
  let X := fun i => (points G i).1
  let Y := fun i => (points G i).2
  have hx (i) : G (Y i) = X (i+1) := rfl
  have hy (i) : G (X i) = Y (i+1) := rfl
  have h₁ : X (2*s+1) = turn r (X 0) := by
    change (points _ _).1 = r * 1
    rw [end_points hr,mul_one]
  have h₂ : Y (2*s+1) = Y 0 := by
    change (points _ _).2 = 0
    rw [end_points hr]
  have hm := points_line hr (amount s)
  have h := reverse_path ⟨s,rfl⟩ (last_step hr s) hs hx hy h₁ h₂ he
    (fun i => hu _ _ _ (hm (i+1)).1 (hm i).1 (hm 0).1)
    (fun i => hv _ _ _ (hm 0).2 (hm i).2 (hm (i+1)).2)
  change _ = _ + E (r*1) 1 at h
  rw [mul_one] at h
  exact h

theorem power_turn (r z : ℂ) (i : ℕ) : (turn r)^[i] z = r^i*z := by
  induction i with
  | zero => simp
  | succ j ih => rw [iterate_succ_apply',ih,turn,pow_succ',mul_assoc]

theorem along_turn (hl : ∀ a w, Along E a w) (r a w : ℂ) (j : ℕ) :
    Along (pull ((turn r)^[j]) E) a w := by
  have h (z : ℂ) (hz : OnLine a w z) :
      OnLine (r^j*a) (r^j*w) ((turn r)^[j] z) := by
    obtain ⟨t,rfl⟩ := hz
    exact ⟨t, by rw [power_turn]; ring⟩
  intro p q v hp hq hv
  exact hl _ _ _ _ _ (h _ hp) (h _ hq) (h _ hv)

/-- Each copy is moved as a whole. The same path can have arbitrarily
many bends. Signed boundary equality alone does not imply simplicity. -/
theorem sum_border {n : ℕ} (hn : r^n = 1) (hr : r * star r = 1) (s : ℕ)
    (hs : Reversed D) (he : ∀ u v, E u v = -E v u) (hl : ∀ a w, Along E a w) :
    ∑ j ∈ range n, ∑ i ∈ range (2*s+1), (-1:ℤ)^i *
      border D (step r (amount s)) 1 0
        (pull ((step r (amount s))^[i]) (pull ((turn r)^[j]) E)) =
    ∑ j ∈ range n, E (r^(j+1)) (r^j) := by
  have h : (turn r)^[n] = id := by
    funext z
    rw [power_turn,hn,one_mul,id_eq]
  refine Eq.trans ?_ ((rotate_sum D 1 E h).trans ?_)
  · apply sum_congr rfl
    intro j _
    change _ = _ + E _ _
    rw [turn,mul_one]
    exact sum_step hr s hs (fun u v => he _ _) (along_turn hl _ _ _ _) (along_turn hl _ _ _ _)
  · simp only [power_turn,mul_one]

end RegularDissection.Glide
