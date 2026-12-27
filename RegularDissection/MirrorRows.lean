import RegularDissection.CommonMotions
import RegularDissection.Strips
import RegularDissection.Oblique

/-! Horizontal rows between two affine endpoints. Translation by an
integer number of steps preserves the choice of fractional order. -/
noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.MirrorRows

theorem unit_sum (t : ℝ) (m : ℕ) :
    (∑ i : Fin m, bit (0 ≤ t - i.val ∧ t - i.val < 1)) = bit (0 ≤ t ∧ t < m) := by
  induction m with
  | zero =>
    have h : ¬ (0 ≤ t ∧ t < 0) := by grind
    simp [bit,h]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_add,Nat.cast_one]
    symm
    apply split_bit <;> grind

theorem row_sum (P : Prop) (t : ℝ) (m : ℕ) :
    (∑ i : Fin m, bit (P ∧ 0 ≤ t - i.val ∧ t - i.val < 1)) =
      bit (P ∧ 0 ≤ t ∧ t < m) := by
  by_cases hp : P
  · simpa only [hp,true_and] using unit_sum t m
  simp [hp,bit]

theorem along (G : Grid) (x : Plane) (i : ℕ) :
    G.p (x - (i:ℝ) • G.u) = G.p x - i ∧ G.q (x - (i:ℝ) • G.u) = G.q x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,add_smul,one_smul,← sub_sub,(G.along _).1,(G.along _).2,ih.1,ih.2]
    exact ⟨by ring,rfl⟩

def row (P : ℝ → ℝ → Prop) (f : ℝ → ℝ) (w x y : ℝ) :=
  bit (P x y ∧ 0 ≤ x-f y ∧ x-f y < w)

theorem full (G : Grid) (P : ℝ → ℝ → Prop) (f : ℝ → ℝ)
    (h : ∀ x y (i : ℕ), P (x-i) y ↔ P x y) (x : Plane) (m : ℕ) :
    total (@translate m G.u) (fun z => row P f 1 (G.p z) (G.q z)) x =
      row P f m (G.p x) (G.q x) := by
  refine (Finset.sum_congr rfl ?_).trans (row_sum (P (G.p x) (G.q x)) (G.p x - f (G.q x)) m)
  intro i _
  have ht : (translate G.u i).symm x = x - (i.val:ℝ) • G.u := by
    change -((i.val:ℝ) • G.u) + x = _
    rw [sub_eq_neg_add]
  simp only [ht,(along G x i.val).1,(along G x i.val).2,row,h,sub_right_comm (G.p x) (i.val:ℝ)]

end RegularDissection.MirrorRows
