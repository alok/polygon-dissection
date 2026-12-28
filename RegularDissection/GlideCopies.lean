import RegularDissection.CrossOutline

/-! Translating and rotating the very same region on all layers. -/
noncomputable section
open Pentagon Filter Finset
open OddFour (root)
namespace RegularDissection.Glide
open Unified

abbrev Copies (n s t : ℕ) := (j : Fin t) × (Fin n × Fin (length j.val s))
def moves (r : Circle) (n s t : ℕ) (i : Copies n s t) :=
  place r s i.1.val i.2.1.val i.2.2.val

theorem size (n s t : ℕ) :
    Fintype.card (Copies n s t) = n*(2*s+1)*t^2 := by
  simp only [Copies,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => n*length j s)]
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ,ih,length]; ring

theorem count_rows (n s t : ℕ) (f : ℕ → ℕ → ℕ → ℤ) :
    ∑ v : Copies n s t, f v.1.val v.2.1.val v.2.2.val =
    ∑ j ∈ range t, ∑ k ∈ range n, ∑ i ∈ range (length j s), f j k i := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range
    (fun j => ∑ k ∈ range n, ∑ i ∈ range (length j s), f j k i)]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range
    (fun k => ∑ i ∈ range (length j.val s), f j.val k i)]
  apply sum_congr rfl
  intro k _
  exact Fin.sum_univ_eq_sum_range (f j.val k.val) _

def copy (r : Circle) (D : Path ℂ) (s j k i : ℕ) (p : Plane) :=
  (-1:ℤ)^i * border D (step r (amount s)) 1 0
    (pull (action r s j k i) (crossing (complexToPlane.symm p)))

theorem count_all {n s t : ℕ} {r : Circle} {D : Path ℂ} {w : Weight}
    (hn : 3 ≤ n) (hr : (r:ℂ) = root n) (ht : 0 < t) (hs : Reversed D)
    (h : ∀ j k i, ∀ᶠ p in residual Plane, -copy r D s j k i p =
      2 * (w ((place r s j k i).symm p):ℤ)) :
    total (moves r n s t) w =ᶠ[residual Plane] mark (enlarged n t) := by
  have h₀ : (r:ℂ)^n = 1 := by
    rw [hr]
    exact (show IsPrimitiveRoot (root n) n from Complex.isPrimitiveRoot_exp n (by omega)).pow_eq_one
  have ha : ∀ᶠ p in residual Plane, ∀ i : Copies n s t,
      -copy r D s i.1.val i.2.1.val i.2.2.val p =
        2 * (w ((moves r n s t i).symm p):ℤ) :=
    eventually_all.mpr fun i => h i.1.val i.2.1.val i.2.2.val
  filter_upwards [ha,frame_index hn ht] with p hp he
  have e := sum_congr (show (univ : Finset (Copies n s t)) = univ from rfl) (fun i _ => hp i)
  rw [sum_neg_distrib,← mul_sum,count_rows n s t (fun j k i => copy r D s j k i p)] at e
  have H := rings h₀ (unit_star r) hs s t (complexToPlane.symm p)
  change - (∑ j ∈ range t, ∑ k ∈ range n,
    block D r s j (pull ((turn r)^[k]) (crossing (complexToPlane.symm p)))) = _ at e
  rw [H,hr,he] at e
  rw [total]
  exact_mod_cast (mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) e).symm

end RegularDissection.Glide
