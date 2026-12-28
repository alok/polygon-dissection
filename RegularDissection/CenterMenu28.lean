import RegularDissection.CenterApproach28
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram) {m : ℕ}

/-- Only four endpoint labels need to be chosen. For a fixed displacement,
    the possible middle words are independent of the actual initial point. -/
theorem finite_menu (hm : 0 < m) (hp : G.p ∣ m) (hq : G.q ∣ m)
    (cycle : (m:ℝ)*G.t=2*Real.pi) (fine : G.costep ≤ G.s/2)
    (domain : ∀ i x, x ∈ G.S i → ‖x‖ ≤ 2*‖G.z‖) (u : ℂ) :
    ∃ M : Fin m → Fin m → Fin m → Fin m → List (ℤ × ℤ),
      ∀ (i j : ℤ) (x : ℂ), x ∈ G.S i → x+u ∈ G.S j → G.link i j u →
      ∃ a b c d, G.Road True i x j (x+u) (M a b c d) := by
  have fq : ‖G.z‖*(G.q*G.t) ≤ G.s/2 := by
    unfold costep at fine
    linarith only [fine,mul_nonneg (norm_nonneg G.z) G.mesh.1.le]
  have fp : G.step ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (G.hs.trans_le G.len)
    unfold costep at fine
    unfold step
    have hq' := mul_pos (Nat.cast_pos.mpr G.hq) G.ht
    linarith only [G.len,fine,G.hs,mul_nonneg (norm_nonneg G.z) hq'.le]
  let D (a b : Fin m) := ray G.z G.t a.val-ray G.z G.t b.val
  let adjustment (a b c d : Fin m) := u+D c d-D a b
  have select (a b c d : Fin m) : ∃ L, ∀ z : ℂ, ‖z‖ ≤ G.s/2 →
      ‖adjustment a b c d‖ ≤ G.s/2 → G.link b.val d.val (adjustment a b c d) →
      G.Road True b.val z d.val (z+adjustment a b c d) L := by
    by_cases h : G.link b.val d.val (adjustment a b c d) ∧ ‖adjustment a b c d‖ ≤ G.s/2
    · obtain ⟨L,f⟩ := G.word fq fp h.1 h.2
      exact ⟨L,fun z hz _ _ => f z hz⟩
    exact ⟨[],fun _ _ q p => (h ⟨p,q⟩).elim⟩
  choose L mid using select
  refine ⟨fun a b c d => ([((↑a.val,↑b.val) : ℤ × ℤ)]++L a b c d)++[((↑d.val,↑c.val) : ℤ × ℤ)],?_⟩
  intro i j x hx hy h
  obtain ⟨a,b,s,l⟩ := G.approach hm hp hq cycle fine hx (domain _ _ hx)
  obtain ⟨c,d,t,r⟩ := G.approach hm hp hq cycle fine hy (domain _ _ hy)
  change ‖x+D a b‖ ≤ _ at s
  change ‖x+u+D c d‖ ≤ _ at t
  have delta : adjustment a b c d = (x+u+D c d)-(x+D a b) := by unfold adjustment; abel
  have short : ‖adjustment a b c d‖ ≤ G.s/2 := by
    rw [delta]
    linarith only [norm_sub_le (x+u+D c d) (x+D a b),s,t]
  have reach : G.link b.val d.val (adjustment a b c d) := by
    have h' := (l.abstract_path.rev.join h).join r.abstract_path
    rw [delta]
    convert h' using 1
    unfold D
    abel
  have f := mid a b c d (x+D a b) (by linarith [G.hs]) short reach
  rw [delta,show x+D a b+((x+u+D c d)-(x+D a b))=x+u+D c d by abel] at f
  exact ⟨a,b,c,d,(l.join f).join r.back⟩

end RegularDissection.Frame.Direct.Diagram
