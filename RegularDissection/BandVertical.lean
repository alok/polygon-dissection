import RegularDissection.BandSamples

/-! Fill the difference of two arbitrary profiles with vertical bars
whenever their next free levels agree modulo the length of a bar. -/
noncomputable section
open Set
open scoped Classical
namespace RegularDissection.Bands
variable {m n : ℕ} [NeZero m] {D : Set XY}

theorem int_pos : 0 < (m : ℤ) := by exact_mod_cast (NeZero.pos m)

theorem residue_le {a : ℤ} (ha : 0 ≤ a) : a % (m : ℤ) ≤ a := by
  by_cases ht : a < (m : ℤ)
  · exact (Int.emod_eq_of_lt ha ht).le
  exact (Int.emod_lt_of_pos _ int_pos).le.trans (le_of_not_gt ht)

theorem Paved.vertical (hd : north ∈ D) (a b : ℕ → Glyph) (F G : ℤ → ℤ → ℤ)
    (hm : ∀ i < n, ∀ p ∈ unit, F (a i p) (b i p) ≡ G (a i p) (b i p) [ZMOD m]) :
    Paved m D (slab n (fun i p => F (a i p) (b i p)) (fun i p => G (a i p) (b i p))) := by
  let P := fun k l j => F k l ≤ j ∧ j < G k l ∧ j ≡ F k l [ZMOD m]
  have hf (k l : ℤ) : {j | P k l j}.Finite :=
    (finite_Ico (F k l) (G k l)).subset fun _ h => ⟨h.1,h.2.1⟩
  refine .bar hd (sample_shape n a b P hf) ?_ ?_ ?_
  · rintro _ ⟨i,hi,p,hp,j,⟨hl,hu,he⟩,rfl⟩ k
    have hv := Int.le_of_dvd (sub_pos.mpr hu)
      (Int.modEq_iff_dvd.mp (he.trans (hm i hi p hp)))
    rw [cell_north]
    exact (mem_slab hp).mpr ⟨hi,by omega,by omega⟩
  · rintro _ ⟨i,hi,p,hp,j,⟨hl,hu⟩,rfl⟩
    dsimp only at hl hu
    let t := j - F (a i p) (b i p)
    let r := t % (m : ℤ)
    have hr : 0 ≤ r := Int.emod_nonneg _ int_pos.ne'
    have hu' : r < m := Int.emod_lt_of_pos _ int_pos
    have hl' : r ≤ t := residue_le (sub_nonneg.mpr hl)
    have he : j-r ≡ F (a i p) (b i p) [ZMOD m] := by
      have h : j-r ≡ j-t [ZMOD m] := (Int.mod_modEq t _).sub_left j
      rwa [show j-t = F (a i p) (b i p) by unfold t; omega] at h
    refine ⟨cell i p (j-r),(mem_region hp).mpr ⟨hi,?_,by omega,he⟩,⟨r.toNat,by omega⟩,?_⟩
    · unfold t at hl'; omega
    rw [cell_north]
    congr 1
    dsimp
    omega
  · rintro _ ⟨i,_,p,hp,j,⟨_,_,hj⟩,rfl⟩ _ ⟨k,_,q,hq,l,⟨_,_,hl⟩,rfl⟩ r s he
    rw [cell_north,cell_north] at he
    obtain ⟨rfl,rfl,hc⟩ := cell_inj hp hq he
    have hm' : (r.val : ℤ) ≡ s.val [ZMOD m] :=
      (hj.trans hl.symm).add_left_cancel (hc ▸ Int.ModEq.refl _)
    exact Fin.ext (by simpa [Nat.mod_eq_of_lt r.isLt,Nat.mod_eq_of_lt s.isLt,Nat.ModEq] using
      Int.natCast_modEq_iff.mp hm')

end RegularDissection.Bands
