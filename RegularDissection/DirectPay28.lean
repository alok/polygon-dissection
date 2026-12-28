import RegularDissection.DirectAbsolute28
import RegularDissection.DirectNarrow28

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

/-- Sum over the entire plane and all reference labels, then over a
finite partition of the displacement parameter. Its weights can be the
areas of the cells, with no upper bound on their number. -/
theorem price {m : ℕ} {ι : Type*} (I : Finset ι) (P : ι → Script)
    (n : ℕ) (size : ∀ i ∈ I, (P i).size+1=2^(n+1))
    (μ : ι → ℝ) (pos : ∀ i ∈ I, 0 ≤ μ i)
    {w : ι → Fin m × ℂ → ℝ} {M : ℝ} (nn : 0 ≤ M)
    (bound : ∀ i ∈ I, ∀ t, |w i t| ≤ M) (a : ℤ) (b : ℂ) :
    ∑ i ∈ I, μ i * ∑' t : Fin m × ℂ, |w i t * G.flux (hit m a b) (P i) t.1.val t.2| ≤
      (∑ i ∈ I, μ i) * (4*((2:ℝ)^(n+1)-1)*M) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (pos i hi)
  have eq : ((P i).size:ℝ)+1=2^(n+1) := by exact_mod_cast size i hi
  rw [← eq,add_sub_cancel_right]
  exact (G.absolute nn (bound i hi) a b (P i)).2

/-- Both conservation and support hold on the realized disk, without
choosing a representative for the source layer separately. -/
theorem effects {P : Script} {v : ℂ} (usable : G.Usable P v)
    {U V : ℤ → ℂ → ℝ}
    (hu : ∀ a b : ℤ, (G.p:ℤ) ∣ b-a → U b=U a)
    (hv : ∀ a b : ℤ, (G.q:ℤ) ∣ b-a → V b=V a)
    {j : ℤ} {x : ℂ} (hx : x ∈ G.S j) (hy : ‖x+G.rot j v‖ ≤ G.s) :
    G.flux (G.gradient U V) P j x = U j x-U j (x+G.rot j v) ∧
    ∀ F, (∀ a x y, G.edge a x y → F a x = 0) → G.flux F P j x=0 := by
  have run := usable j j (by simp) x hx hy
  exact ⟨G.balance hu hv run,fun _ vanish => G.supported vanish run⟩

end RegularDissection.Frame.Direct.Diagram
