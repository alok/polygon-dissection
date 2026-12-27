import RegularDissection.Bisect
import RegularDissection.Group
import Mathlib.Logic.Equiv.Fin.Basic

/-! Consecutive blocks of rotations, with or without a reflected row. -/
noncomputable section
open Set Pentagon
open OddFour (alpha polygon)
open RegularDissection.Fan

namespace RegularDissection
variable {n k : ℕ}

theorem from_frame {ι : Type*} [Fintype ι] {P : Set Plane} {g : ι → (Plane ≃ᵢ Plane)}
    (hd : Dissects (frame n) P g) (hk : Fintype.card ι = k) : CanDissect n k := by
  let f := (linearRotate (-alpha n)).toIsometryEquiv
  have h : f.symm '' frame n = polygon n := by
    change f.symm '' (f '' polygon n) = _
    rw [image_image]
    simp
  have hm := hd.move f.symm
  rw [h] at hm
  exact hm.canDissect hk

theorem twice_sides (hn : 3 ≤ n) : CanDissect n (2 * n) := by
  let _ : NeZero n := ⟨by omega⟩
  exact from_frame (dihedral hn) (by simp [mul_comm])

private theorem block_index {a t : ℕ} [NeZero a] [NeZero t] (i : Fin a) (j : Fin t) :
    finProdFinEquiv (i,j) = finProdFinEquiv (i,(0 : Fin t)) + finProdFinEquiv ((0 : Fin a),j) := by
  apply Fin.ext
  rw [Fin.val_add]
  change j.val + t * i.val = ((0 + t * i.val) + (j.val + t * 0)) % (a * t)
  rw [zero_add, Nat.mul_zero, add_zero, Nat.add_comm (t * i.val)]
  exact (Nat.mod_eq_of_lt (finProdFinEquiv (i,j)).isLt).symm

/-- A block in each row is the image of the first block by a single motion.
The rows need not form a group. -/
theorem group_rotations {ι : Type*} [Fintype ι] {P : Set Plane}
    (g : ι → (Plane ≃ᵢ Plane)) (hn : 0 < n) (hk : k ∣ n)
    (hd : Dissects (frame n) P
      (fun ib : Fin n × ι => (spin ib.1).toIsometryEquiv.trans (g ib.2))) :
    CanDissect n (Fintype.card ι * k) := by
  obtain ⟨t,rfl⟩ := hk
  let _ : NeZero k := ⟨(Nat.pos_of_mul_pos_right hn).ne'⟩
  let _ : NeZero t := ⟨(Nat.pos_of_mul_pos_left hn).ne'⟩
  let outer (bi : ι × Fin k) :=
    (spin (finProdFinEquiv (bi.2,(0 : Fin t)))).toIsometryEquiv.trans (g bi.1)
  let inner (j : Fin t) := (spin (finProdFinEquiv ((0 : Fin k),j))).toIsometryEquiv
  let e : (ι × Fin k) × Fin t ≃ Fin (k * t) × ι :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl ι).prodCongr finProdFinEquiv).trans (Equiv.prodComm _ _))
  have d : Dissects (frame (k*t)) P
      (fun u : (ι × Fin k) × Fin t => (inner u.2).trans (outer u.1)) := by
    convert hd.reindex e using 1
    funext ⟨⟨b,i⟩,j⟩
    ext x : 1
    change g b (spin (finProdFinEquiv (i,(0 : Fin t)))
      (spin (finProdFinEquiv ((0 : Fin k),j)) x)) = g b (spin (finProdFinEquiv (i,j)) x)
    rw [← spin_add, ← block_index]
  exact from_frame (Dissects.group (f := inner) (g := outer) d) (by simp)

theorem divides_sides (hn : 3 ≤ n) (hk : k ∣ n) : CanDissect n k := by
  let _ : NeZero n := ⟨by omega⟩
  have h := group_rotations (fun _ : Unit => IsometryEquiv.refl Plane)
    (by omega : 0 < n) hk ((dissect hn).reindex (Equiv.prodPUnit _))
  simpa using h

/-- A divisor of the dihedral order gives a dissection, even for `k = 1`. -/
theorem divides_twice_sides (hn : 3 ≤ n) (hk : k ∣ 2 * n) : CanDissect n k := by
  let _ : NeZero n := ⟨by omega⟩
  rcases Nat.even_or_odd k with ⟨a,ha⟩ | ho
  · rw [← two_mul] at ha
    subst k
    obtain ⟨t,ht⟩ := hk
    rw [Nat.mul_assoc] at ht
    have he : a ∣ n := ⟨t, by omega⟩
    simpa only [Fintype.card_bool] using
      group_rotations mirror (by omega) he (dihedral hn)
  · exact divides_sides hn (ho.coprime_two_right.dvd_of_dvd_mul_left hk)

end RegularDissection
