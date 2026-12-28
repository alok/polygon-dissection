import RegularDissection.CurrentRegular28

open OddFour (Rule)
open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.IntegerPath
open Direct Central.Schedule
variable {G : Diagram} {m : ℕ} {P Q : Sheet}

theorem Has.times (h : Has G m P Q) (n : ℤ) : Has G m (n • P) (n • Q) := by
  have a (k : ℕ) : Has G m (k • P) (k • Q) := by
    induction k with
    | zero => simpa only [zero_smul] using (Has.zero (G:=G) (m:=m))
    | succ k ih => simpa only [succ_nsmul] using ih.add h
  rcases le_total 0 n with l|l
  · rw [← Int.toNat_of_nonneg l,natCast_zsmul,natCast_zsmul]
    exact a _
  have t : n= -((-n).toNat:ℤ) := by rw [Int.toNat_of_nonneg (by omega),neg_neg]
  rw [t,neg_smul,neg_smul,natCast_zsmul,natCast_zsmul]
  exact (a _).neg

/-- Different translated pieces may overlap or cancel. Their algebraic
    multiplicities alone determine row and column totals. -/
theorem Input.pieces (A : Input G m) {I : Type*} [Fintype I] (c : I → ℤ)
    (i j : I → ℤ) (U : I → ℂ → Prop) (u : I → ℂ)
    (reg : ∀ a, Rule (U a))
    (ends : ∀ a x, U a x → x ∈ G.S (i a) ∧ x+u a ∈ G.B (j a))
    (reach : ∀ a, G.abstractMove false true (i a) (j a) (u a)) :
    Has G m (∑ a, c a • stamp G.p (U a) (i a) 0)
      (∑ a, c a • stamp G.q (U a) (j a) (u a)) :=
  Has.sum (R:=fun a => c a • stamp G.p (U a) (i a) 0)
    (D:=fun a => c a • stamp G.q (U a) (j a) (u a))
    (fun a => (A.patch (reg a) (ends a) (reach a)).times (c a))

/-- The target shape period follows directly from the column equations,
    including points on the boundaries. -/
theorem period_from_columns {ε : ℝ} {f : Fin m → ℂ → ℝ}
    (h : UnitFlow G m ε f) {i j : ℤ} (d : (G.q:ℤ) ∣ j-i) : G.B j=G.B i := by
  have same : labels m G.q j = labels m G.q i := by
    ext a
    simp only [labels,mem_filter,mem_univ,true_and]
    constructor
    · intro g
      rw [show (a.val:ℤ)-i=a.val-j+(j-i) by abel]
      exact dvd_add g d
    intro g
    rw [show (a.val:ℤ)-j=a.val-i-(j-i) by abel]
    exact dvd_sub g d
  ext y
  have e := h.2.2 j y
  rw [same,h.2.2 i] at e
  by_cases p : y ∈ G.B i <;> by_cases q : y ∈ G.B j <;> simp_all only [ite_true,
    ite_false,one_ne_zero,zero_ne_one]

theorem input (hm : 0 < m) (hp : G.p ∣ m) (hq : G.q ∣ m)
    (cycle : (m:ℝ)*G.t=2*Real.pi) (fine : G.costep ≤ G.s/2)
    (domain : ∀ i x, x ∈ G.S i → ‖x‖ ≤ 2*‖G.z‖)
    (poly : G.Polygonal) {ε : ℝ} {f : Fin m → ℂ → ℝ} (flow : UnitFlow G m ε f) :
    Input G m :=
  ⟨⟨hm,hp,hq,cycle,fun _ _ d =>
    period_from_columns flow (dvd_trans (by exact_mod_cast hq : (G.q:ℤ) ∣ m) d)⟩,
    fine,domain,poly,ε,f,flow⟩

end RegularDissection.Frame.IntegerPath
