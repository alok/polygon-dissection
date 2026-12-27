import RegularDissection.BandWide
import RegularDissection.TripleSides

/-! The same family of n(s+2) motions realizes a bar in every direction
obtained from a fixed vertical step by a rotation or a change of sign. -/
noncomputable section
open Pentagon Set
namespace RegularDissection
variable {n s : ℕ} {A u : Plane} {p : Weight}

theorem Direction.neg (h : Direction n A u) : Direction n A (-u) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,by rw [neg_neg]; exact hi.symm⟩

theorem Direction.scale (h : Direction n A u) (r : ℝ) : Direction n (r • A) (r • u) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  rw [map_smul]
  rcases hi with he|he
  · exact .inl (by rw [he])
  exact .inr (by rw [he,smul_neg])

namespace Tri

theorem two_ends [NeZero n] (hA : reflectLinear A = -A) (hp : HasRule p)
    (i : Fin n) (b : Bool) (s : ℕ) :
    OrbitTiling n (rays n s A)
      (∑ j : Fin (s+2), shift ((j.val:ℝ) • side i A b) p) := by
  let d := side i A b
  let q := shift ((s+1:ℝ) • d) p
  have h₁ := ray hp b s A i
  have h₂ := ray (show HasRule q from hp.shift _) (!b) s A i
  have he : (∑ j : Fin s, face n (!b) (shift ((j.val+1:ℝ) • side i A (!b)) q)) =
      ∑ j : Fin s, face n (!b) (shift ((j.val+1:ℝ) • d) p) := by
    rw [← Equiv.sum_comp (Fin.revPerm (n := s))
      (fun j => face n (!b) (shift ((j.val+1:ℝ) • d) p))]
    refine Finset.sum_congr rfl fun j _ => congrArg (face n (!b)) ?_
    have hr : (((Fin.revPerm j).val:ℝ)+1) = (s+1:ℝ)-(j.val+1) := by
      change ((j.rev.val:ℝ)+1) = _
      rw [Fin.val_rev,Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hr,side_flip i hA]
    change shift ((j.val+1:ℝ) • -d) (shift ((s+1:ℝ) • d) p) = _
    funext z
    simp only [shift,smul_neg,sub_smul]
    congr 1
    abel
  rw [he] at h₂
  apply Fits.orbit
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  have hz : shift 0 p = p := by funext x; simp [shift]
  simp only [Fin.val_castSucc,Fin.val_zero,Fin.val_succ,Fin.val_last,Nat.cast_zero,
    zero_smul,hz,Nat.cast_add,Nat.cast_one,dihedralSum_add,dihedralSum_sum]
  convert h₁.add h₂ using 1
  rw [add_add_add_comm,← Finset.sum_add_distrib]
  dsimp only [d,q]
  simp_rw [face_pair]
  abel

theorem straight [NeZero n] (hA : reflectLinear A = -A) (hu : Direction n A u)
    (hp : HasRule p) (s : ℕ) :
    OrbitTiling n (rays n s A) (∑ j : Fin (s+2), shift ((j.val:ℝ) • u) p) := by
  obtain ⟨i,hi⟩ := hu
  rcases hi with he|he
  · simpa [side,he] using two_ends hA hp i true s
  simpa [side,hA,he] using two_ends hA hp i false s

end Tri
end RegularDissection
