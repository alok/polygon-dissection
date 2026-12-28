import RegularDissection.PairBand28

namespace RegularDissection.Frame
open Path28

/-- A linear functional takes the same nonzero increment on both axes.
    No two vertices of a monotone correction can coincide. -/
theorem fold_injective28 {A B : ℂ}
    (hab : A.re*B.im-A.im*B.re ≠ 0) {n : ℕ} {p : ℕ → ℂ}
    (h : ∀ k < n, p (k+1)-p k = -A ∨ p (k+1)-p k = -B)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (he : p i = p j) : i = j := by
  let f := fun z : ℂ => (A.re-B.re)*z.im-(A.im-B.im)*z.re
  have eq (k) (hk : k ≤ n) :
      f (p k) = f (p 0) - (k:ℝ)*(A.re*B.im-A.im*B.re) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev :=  ih (by omega)
      have step : f (p (k+1)-p k) = -(A.re*B.im-A.im*B.re) := by
        rcases h k hk with g|g <;> rw [g] <;>
          simp only [f,Complex.neg_re,Complex.neg_im] <;> ring
      simp only [f,Complex.sub_re,Complex.sub_im] at step prev ⊢
      push_cast
      linarith only [step,prev]
  have hv := eq i hi
  rw [he,eq j hj] at hv
  have hh : (i:ℝ) = j := mul_right_cancel₀ hab (by linarith only [hv])
  exact_mod_cast hh

/-- Six small pairs immediately followed by the unpaired letter.
    Input d,e are the total displacement in the oriented axes.
    The path contains all prefix endpoints, then one monotone correction. -/
theorem route28 {A B R : ℂ} {S D : ℝ} (w : ℕ → ℂ)
    (hs : S < 0.422*D) (ha : axis28 S A) (hb : axis28 S B)
    (hab : A.re*B.im-A.im*B.re ≠ 0)
    (hr : ‖1-R‖ ≤ 0.000404) (hw : ∀ i < 6, w (2*i+1) = -(R*w (2*i)))
    (hu : ∀ i ≤ 6, ‖w (2*i)‖ ≤ 0.501*S)
    (hv : ∀ i ≤ 6, |(w (2*i)).im| ≤ 0.501*0.24159*S)
    {x y d e : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (he : travel28 w 13 = (d:ℂ)*A+(e:ℂ)*B)
    {i j : ℕ} (hi : |x+d-i| ≤ 1/2) (hj : |y+e-j| ≤ 1/2) :
    let z := (x:ℂ)*A+(y:ℂ)*B
    (∀ k ≤ 13, safe28 D (z+travel28 w k)) ∧
    ∃ p : ℕ → ℂ, p 0 = z+travel28 w 13 ∧
      p (i+j) = atStep (z+travel28 w 13) A B i j ∧ (∀ k, safe28 D (p k)) ∧
      (∀ k < i+j, p (k+1)-p k = -A ∨ p (k+1)-p k = -B) ∧
      ∀ a ≤ i+j, ∀ b ≤ i+j, p a = p b → a = b := by
  have hs' := (norm_nonneg _).trans ha.1
  have ht (k) (hk : k ≤ 13) : short28 S (travel28 w k) := by
    have h := rotated_pairs28 w hr (fun i hi => hu i hi.le) hw
    obtain ⟨u,v⟩ := six_pairs28 w hs' h hu hv k hk
    unfold short28
    split_ifs at * <;> constructor <;> linarith only [u,v,hs']
  constructor
  · intro k hk
    simpa using safe_offset28 hs ha hb (ht k hk) hx hy (t:=1) (by norm_num)
  obtain ⟨p,h₀,h₁,h₂,h₃,_⟩ := fold_safe28 hs ha hb (ht 13 le_rfl) hx hy he hi hj
  exact ⟨p,h₀,h₁,h₂,h₃,fun _ a _ b => fold_injective28 hab h₃ a b⟩

end RegularDissection.Frame
