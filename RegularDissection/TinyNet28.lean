import RegularDissection.TinySeries28
import RegularDissection.DirectPay28
open Metric
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

/-- The script, once selected for its displacement, is legal exactly
where it is used in the averaging operation. -/
theorem actual (fine : G.err ≤ G.s/104) {u : ℂ} (init : G.Initial u) (n : ℕ) :
    ∃ (P : Script) (v : ℂ), P.size=2^n ∧ G.Usable P v ∧ ‖v-u‖ < 1.5*G.err*G.step^n := by
  obtain ⟨r,l,big,small⟩ := G.fixed_width (by linarith [G.hs])
  obtain ⟨P,v,sz,_,ev,ok⟩ := G.tiny_series fine l big small init n
  obtain ⟨hs,_,_,h⟩ := G.single_step fine
  refine ⟨P,v,sz,?_,ev⟩
  intro i j h₀ x hx b
  have t := norm_add_le (x+G.rot j v) (G.rot j (u-v))
  rw [G.rot_norm,norm_sub_rev u v,G.rot_sub,show x+G.rot j v+(G.rot j u-G.rot j v) =
      x+G.rot j u by abel] at t
  have e := ev.trans_le (mul_le_of_le_one_right (by linarith only [l,small])
      (pow_le_one₀ hs.le (by linarith)))
  exact ok i j h₀ x hx (by linarith only [e,t,b,G.hs,fine])

theorem table (fine : G.err ≤ G.s/104) (n : ℕ)
    {W : Set ℂ} (compact : IsCompact W) (init : ∀ u ∈ W, G.Initial u) :
    ∃ F : Finset (Script × ℂ),
      (∀ w ∈ F, w.1.size=2^n ∧ G.Usable w.1 w.2) ∧
      ∀ u ∈ W, ∃ w ∈ F, ‖w.2-u‖ < 1.5*G.err*G.step^n := by
  classical
  let r := 1.5*G.err*G.step^n
  choose P v spec using fun u : W => G.actual fine (init u u.property) n
  have sub : W ⊆ ⋃ a : W, ball (v a) r := by
    intro u h
    refine Set.mem_iUnion.mpr ⟨⟨u,h⟩,?_⟩
    rw [mem_ball,dist_eq_norm,norm_sub_rev]
    exact (spec ⟨u,h⟩).2.2
  obtain ⟨J,hJ⟩ := compact.elim_finite_subcover _ (fun _ => isOpen_ball) sub
  refine ⟨J.image (fun a => (P a,v a)),?_,?_⟩
  · intro w hw
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨(spec a).1,(spec a).2.1⟩
  · intro u hu
    obtain ⟨a,ha,h⟩ := Set.mem_iUnion₂.mp (hJ hu)
    rw [mem_ball,dist_eq_norm,norm_sub_rev] at h
    exact ⟨_,Finset.mem_image.mpr ⟨a,ha,rfl⟩,h⟩

theorem table_price {m n : ℕ} {F : Finset (Script × ℂ)}
    (ok : ∀ w ∈ F, w.1.size=2^n ∧ G.Usable w.1 w.2)
    {μ : Script × ℂ → ℝ} (pos : ∀ w ∈ F, 0 ≤ μ w)
    {f : Script × ℂ → Fin m × ℂ → ℝ} {M : ℝ} (nn : 0 ≤ M)
    (bound : ∀ w ∈ F, ∀ t, |f w t| ≤ M) (a : ℤ) (b : ℂ) :
    ∑ w ∈ F, μ w * ∑' t : Fin m × ℂ, |f w t * G.flux (hit m a b) w.1 t.1.val t.2| ≤
      (∑ w ∈ F, μ w) * (4*(2:ℝ)^n*M) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w hw
  have p := (G.absolute nn (bound w hw) a b w.1).2
  rw [(ok w hw).1,Nat.cast_pow,Nat.cast_ofNat] at p
  exact mul_le_mul_of_nonneg_left p (pos w hw)

end RegularDissection.Frame.Direct.Diagram
