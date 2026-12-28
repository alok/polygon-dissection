import RegularDissection.StrictArc28

noncomputable section
open Finset
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m N : ℕ}

/-- A block fitting inside the annulus cannot wind around a full circle.
    Reduce each integer index separately. No periodicity of target sets
    is needed, since the same annulus belongs to every layer. -/
theorem legal_block (hp : G.p ∣ m) (ht : (m:ℝ)*G.t = 2*Real.pi)
    (fit : ((N:ℝ)+1)*‖G.z‖*(G.p*G.t) ≤ 5*G.s)
    (i : ℤ) {x : ℂ} (src : x ∈ G.S i) (small : ‖x‖ ≤ 2*‖G.z‖) :
    ∃ U : Finset (Fin m), U.card = N+1 ∧ U ⊆ labels m G.p i ∧
      ∀ a ∈ U, G.edge a.val x (x+ray G.z G.t a.val) := by
  have short : G.p*N < m := by
    have z := G.hs.trans_le G.len
    have hit : ((G.p:ℝ)*N)*G.t < m*G.t := by
      rw [ht]
      apply (mul_lt_mul_iff_right₀ z).mp
      have h := mul_lt_mul_of_pos_left Real.pi_gt_three z
      linarith only [fit,G.len,h,z,mul_pos z G.mesh.1]
    exact_mod_cast (mul_lt_mul_iff_left₀ G.ht).mp hit
  obtain ⟨k,hk⟩ := G.block_arc fit i small
  have pm : (0:ℤ) < m := by omega
  let j (l : ℕ) : ℤ := i+G.p*(k+l)
  let a (l : ℕ) : Fin m := ⟨(j l % (m:ℤ)).toNat,by
    have := Int.emod_nonneg (j l) pm.ne'
    have := Int.emod_lt_of_pos (j l) pm
    omega⟩
  have rem (l : ℕ) : (m:ℤ) ∣ j l-(a l).val := by
    apply Int.modEq_iff_dvd.mp
    unfold Int.ModEq
    change (((j l % (m:ℤ)).toNat:ℤ) % (m:ℤ)) = _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pm.ne'),Int.emod_emod]
  have lay (l : ℕ) : (G.p:ℤ) ∣ (a l).val-i := by
    have h : (G.p:ℤ) ∣ j l-i := ⟨k+l,by unfold j;ring⟩
    have r : (G.p:ℤ) ∣ j l-(a l).val := dvd_trans (by exact_mod_cast hp) (rem l)
    simpa using dvd_sub h r
  refine ⟨(range (N+1)).image a, ?_,?_,?_⟩
  · rw [card_image_of_injOn,card_range]
    have lt (l : ℕ) (hl : l ∈ range (N+1)) : (G.p:ℤ)*l < (m:ℤ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_left G.p
        (Nat.le_of_lt_succ (mem_range.mp hl))) short
    intro l hl r hr e
    have q := dvd_sub (rem l) (rem r)
    rw [e,sub_sub_sub_cancel_right,show j l-j r=(G.p:ℤ)*l-G.p*r by unfold j;ring] at q
    have d := Int.modEq_iff_dvd.mpr q
    unfold Int.ModEq at d
    rw [Int.emod_eq_of_lt (by positivity) (lt r hr),Int.emod_eq_of_lt (by positivity)
      (lt l hl)] at d
    have np : (G.p:ℤ) ≠ 0 := by exact_mod_cast G.hp.ne'
    exact_mod_cast (mul_left_cancel₀ np d).symm
  · intro b hb
    obtain ⟨l,_,rfl⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨mem_univ _,lay l⟩
  · intro b hb
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hb
    refine ⟨by rw [G.period _ _ (lay l)]; exact src, G.ring _ _ ?_,rfl⟩
    rw [← circle_period ht _ _ (rem l)]
    exact hk l (Nat.le_of_lt_succ (mem_range.mp hl))

end RegularDissection.Frame.Central.Schedule
