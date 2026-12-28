import RegularDissection.OscSides28

open Finset
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m : ℕ} {R : Schedule G} {f : Fin m → ℂ → ℝ} {P : ℝ}

def labels (m p : ℕ) (i : ℤ) := univ.filter (fun j : Fin m => (p:ℤ) ∣ j.val-i)
def select (p : ℕ) (i j : ℤ) : ℝ := if (p:ℤ) ∣ j-i then 1 else 0

theorem period_select (p : ℕ) (i a b : ℤ) (d : (p:ℤ) ∣ b-a) :
    select p i b = select p i a := by
  have e : (p:ℤ) ∣ b-i ↔ (p:ℤ) ∣ a-i := by
    constructor
    · intro h
      simpa using dvd_sub h d
    · intro h
      rw [show b-i=b-a+(a-i) by ring]
      exact dvd_add d h
  simp only [select,e]

theorem Routed.layers (h : R.Routed f P) (hm : 0 < m) (hp : G.p ∣ m)
    (hq : G.q ∣ m) (ht : (m:ℝ)*G.t=2*Real.pi) (i : ℤ) (y : ℂ) :
    (∑ a ∈ labels m G.p i, R.correction f a.val y) = ∑ j ∈ labels m G.p i, f j y ∧
    (∑ a ∈ labels m G.q i, R.correction f a.val (y-ray G.z G.t a.val)) = 0 := by
  constructor
  · simpa only [select,labels,sum_filter,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero]
      using h.source hm hp _ (period_select G.p i) y
  · simpa only [select,labels,sum_filter,ite_mul,one_mul,zero_mul]
      using h.target hm hq ht _ (period_select G.q i) y

end RegularDissection.Frame.Central.Schedule
