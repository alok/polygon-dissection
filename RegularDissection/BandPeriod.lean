import RegularDissection.BandSlopeCut

/-! Complete periods in the two grid coordinates. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} {G : Type*} [AddCommGroup G]

theorem cycle_nat (f : ℕ → G) (h : ∀ i, f (i+m) = f i) (k : ℕ) :
    (∑ i : Fin m, f (i.val+k)) = ∑ i : Fin m, f i.val := by
  have he : (∑ i ∈ Finset.range (m+k),f i) = ∑ i ∈ Finset.range (k+m),f i := by
    rw [Nat.add_comm m k]
  rw [Finset.sum_range_add,Finset.sum_range_add] at he
  have ha (i : ℕ) : f (m+i) = f i := by rw [Nat.add_comm,h]
  simp_rw [ha] at he
  rw [add_comm] at he
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+k)), Fin.sum_univ_eq_sum_range f]
  simpa only [Nat.add_comm k] using (add_left_cancel he).symm

theorem cycle_int (f : ℤ → G) (h : ∀ i, f (i+m) = f i) (z : ℤ) :
    (∑ i : Fin m, f (z+i.val)) = ∑ i : Fin m, f i.val := by
  let g := fun r : ℤ => ∑ i : Fin m, f (r+i.val)
  have hh (r : ℤ) : g (r+1) = g r := by
    let u := fun i : ℕ => f (r+i)
    have hp (i : ℕ) : u (i+m) = u i := by
      dsimp only [u]
      rw [Nat.cast_add,← add_assoc,h]
    have he := cycle_nat u hp 1
    have he' (i : Fin m) : u (i.val+1) = f (r+1+i.val) := by
      dsimp only [u]; congr 1; omega
    simp_rw [he'] at he
    exact he
  have hg (r : ℤ) : g r = g 0 := by
    induction r using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [hh,ih]
    | pred k ih => rw [← hh,sub_add_cancel,ih]
  simpa only [g,zero_add] using hg z

namespace System
variable [NeZero m] (R : System m)

def totalSlope (a c : ℝ) := ∑ i : Fin m, R.value i.val (incline a c i)

theorem piece_period (c : ℝ) (v : XY) (S : Set XY) (hs : Shape S) (hu : S ⊆ unit) (i : ℕ) :
    R.piece v (i+m) (incline 1 c (i+m)) S = R.piece v i (incline 1 c i) S := by
  rw [piece,piece,R.value_period]
  apply R.value_mod
  intro p
  rw [localize_val _ (wrap_shape v hs hu),localize_val _ (wrap_shape v hs hu)]
  split
  · next hp =>
      obtain ⟨x,_,rfl⟩ := hp
      rw [incline_at _ _ _ (wrap_mem v x),incline_at _ _ _ (wrap_mem v x)]
      have he : slope 1 c (i+m) (wrap v x) = slope 1 c i (wrap v x) + m := by
        unfold slope; push_cast; ring
      rw [he,Int.floor_add_natCast,Int.neg_modEq_neg]
      exact Int.add_modEq_right
  rfl

end System
end RegularDissection.Bands
