import RegularDissection.OrbitSums

/-! Read orbit multiplicities as inverse-image counts for the original motions. -/

noncomputable section
open Set Pentagon Filter

namespace RegularDissection
variable {n : ℕ}

def around (ib : Fin n × Bool) : Plane ≃ᵢ Plane :=
  (Fan.mirror ib.2).trans (spin ib.1).toIsometryEquiv.symm

theorem around_sum (n : ℕ) (p : Weight) : total (@around n) p = dihedralSum n p := by
  have h (x : Plane) : (Fan.mirror true).symm x = reflectIsometry x :=
    (Fan.mirror true).symm_apply_eq.mpr (reflectIsometry_involutive x).symm
  funext x
  rw [total, Fintype.sum_prod_type, dihedralSum, Pi.add_apply, rotations, rotations,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool, add_comm]
  change p (spin i x) + p ((Fan.mirror true).symm (spin i x)) = _
  rw [h]
  rfl

theorem fundamental_count (hn : 3 ≤ n) :
    dihedralSum n (mark (Fan.half n)) =ᶠ[residual Plane] mark (Fan.frame n) := by
  let _ : NeZero n := ⟨by omega⟩
  have hd : Dissects (Fan.frame n) (Fan.half n) (@around n) := by
    let e := (Equiv.neg (Fin n)).prodCongr (Equiv.refl Bool)
    convert ((Fan.dissect hn).refine (Fan.bisect hn)).reindex e using 1
    funext ⟨i,b⟩
    ext x : 1
    change (spin i).symm (Fan.mirror b x) = spin (-i) (Fan.mirror b x)
    exact (spin i).symm_apply_eq.mpr (spin_spin_neg i _).symm
  rw [← around_sum]
  exact hd.count

theorem total_congr {ι : Type*} [Fintype ι] (g : ι → (Plane ≃ᵢ Plane))
    {p q : Weight} (h : p =ᶠ[residual Plane] q) :
    total g p =ᶠ[residual Plane] total g q := by
  have he : ∀ᶠ x in residual Plane, ∀ i, p ((g i).symm x) = q ((g i).symm x) :=
    eventually_all.mpr fun i => residual_move (g i).symm (p := fun x => p x = q x) h
  filter_upwards [he] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

theorem dihedralSum_congr (n : ℕ) {p q : Weight} (h : p =ᶠ[residual Plane] q) :
    dihedralSum n p =ᶠ[residual Plane] dihedralSum n q := by
  rw [← around_sum, ← around_sum]
  exact total_congr _ h

end RegularDissection
