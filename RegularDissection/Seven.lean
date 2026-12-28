import RegularDissection.SevenCount
import RegularDissection.SevenPositive

/-! For each positive t, the seven polygons of the fixed table, with the
same five motions and all their turns by multiples of three sectors. -/
noncomputable section
open OddFour (root polygon)
namespace RegularDissection.Seven

theorem explicit_dissection {t : ℕ} (ht : 0 < t) :
    Dissects (polygon (6*t)) (prototype (root (6*t)) seven 10 (by decide))
      (fun i => normalized (s := 10) (by norm_num) (moves (step (6*t)) t i)) := by
  have h := dissect (r := step (6*t)) ht (by decide : 0 < 10) (step_eq _) (by rw [step_eq]; exact good (by omega))
    (Q := seven) (by decide) checked
  simpa only [Nat.cast_ofNat,step_eq] using h

theorem six_ten {t : ℕ} (ht : 0 < t) : CanDissect (6*t) (10*t) :=
  (explicit_dissection ht).canDissect (by simp; ring)

end RegularDissection.Seven
