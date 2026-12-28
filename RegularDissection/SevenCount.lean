import RegularDissection.SevenMotion

/-! The coefficient test for five copies per three sectors recovers
a dissection by the specified closed union of triangle faces. -/

noncomputable section
open Set Filter Pentagon Finset
open OddFour (root polygon)
open scoped ComplexConjugate Classical
namespace RegularDissection.Seven
open Glide Unified

def row (r : Circle) (j : ℕ) : Fin 5 → Motion :=
  ![motion r (3*j+0) false 0,motion r (3*j+1) false 0,motion r (3*j+2) false 0,
    motion r (3*j+0) false 2,motion r (3*j+1) true 2]

def moves (r : Circle) (t : ℕ) (i : Fin (2*t) × Fin 5) := row r i.1.val i.2
def copies (Q : List Tr) := Q.flatMap (triangle base) ++ Q.flatMap (triangle once) ++
    Q.flatMap (triangle twice) ++ Q.flatMap (triangle plus) ++
    (Q.flatMap (triangle flip)).map Prod.swap

variable {Q : List Tr} {t k : ℕ} {r : Circle}

theorem five (h : positive r Q) (j : ℕ) : ∀ᶠ p in residual Plane,
    trace r (pull (rot r j) (crossing (complexToPlane.symm p))) (copies Q) =
      2*(total (row r j) (mass r Q) p:ℤ) := by
  filter_upwards [moved_piece h j 0 false 0 (base_eq r),
    moved_piece h j 1 false 0 (once_eq r),moved_piece h j 2 false 0 (twice_eq r),
    moved_piece h j 0 false 2 (plus_eq r),moved_piece h j 1 true 2 (flip_eq r)]
      with p h₀ h₁ h₂ h₃ h₄
  have he (a b : ℂ) : pull (rot r j) (crossing (complexToPlane.symm p)) a b =
      -pull (rot r j) (crossing (complexToPlane.symm p)) b a := crossing_reverse _ _ _
  rw [copies,trace_append,trace_append,trace_append,trace_append,read_flip he,h₀,h₁,h₂,h₃,h₄]
  norm_num [total,Fin.sum_univ_succ,row,sign,sigma]
  ring

theorem all_copies (h : positive r Q) (t : ℕ) : ∀ᶠ p in residual Plane,
    trace r (orbit r (2*t) (crossing (complexToPlane.symm p))) (copies Q) =
      2*(total (moves r t) (mass r Q) p:ℤ) := by
  have e : ∀ᶠ p in residual Plane, ∀ j : Fin (2*t),
      trace r (pull (rot r j.val) (crossing (complexToPlane.symm p))) (copies Q) =
        2*(total (row r j.val) (mass r Q) p:ℤ) :=
    eventually_all.mpr fun j => five h j.val
  filter_upwards [e] with p hp
  rw [orbit_trace,← Fin.sum_univ_eq_sum_range (fun j =>
    trace r (pull (rot r j) (crossing (complexToPlane.symm p))) (copies Q))]
  rw [total,Fintype.sum_prod_type,Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun j _ => hp j

theorem count (ht : 0 < t) (hk : 0 < k) (hr : (r:ℂ) = root (6*t))
    (h : positive r Q) (hc : cancels (boundary Q k) = true) :
    total (moves r t) (mass r Q) =ᶠ[residual Plane] mark (enlarged (6*t) k) := by
  filter_upwards [all_copies h t,frame_index (by omega : 3 ≤ 6*t) hk] with p hp he
  have hpow : ((r:ℂ)^3)^t = -1 := hr.symm ▸ turn_cycle ht
  have hz := (orbit_laws hpow (crossing_reverse (complexToPlane.symm p))
    (crossing_along _)).balanced (unit_star r) hc
  change trace r _ (copies Q ++ rims _) = 0 at hz
  rw [trace_append,hp,rim_eq,show 3*(2*t) = 6*t by omega] at hz
  rw [← hr] at he
  omega

def prototype (r : ℂ) (Q : List Tr) (k : ℕ) (hk : 0 < k) : Set Plane :=
  (Homeomorph.smulOfNeZero (k:ℝ) (by positivity)).symm '' shape r Q

theorem dissect (ht : 0 < t) (hk : 0 < k) (hr : (r:ℂ) = root (6*t))
    (h : positive r Q) (hne : Q ≠ []) (hc : cancels (boundary Q k) = true) :
    Dissects (polygon (6*t)) (prototype r Q k hk)
      (fun i => normalized (s := (k:ℝ)) (by positivity) (moves r t i)) :=
  scaled_support (by omega) (by positivity) (solid h hne) (support r Q) (count ht hk hr h hc)

end RegularDissection.Seven
