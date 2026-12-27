import RegularDissection.HookCopy
import RegularDissection.WideGrid

/-! A common translation direction cuts the two arms into any
prescribed number of translates simultaneously. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Hex

def long (G : Grid) (x : Plane) := 0 ≤ G.q x-G.p x ∧ G.q x-G.p x < 2
def short (G : Grid) (x : Plane) := -1 ≤ G.q x-G.p x ∧ G.q x-G.p x < 0
def slice (G : Grid) (t : ℝ) : Weight := fun x =>
  bit (long G x ∧ 0 ≤ t*G.p x ∧ t*G.p x < 1) +
  bit (short G x ∧ 0 ≤ t*G.q x ∧ t*G.q x < 1)

theorem slice_rule (G : Grid) (t : ℝ) : HasRule (slice G t) := by
  have a := G.second.sub G.first
  have h (u v : ℝ) (p : Plane → ℝ) (h : Coordinate p) :
      HasRule (fun x => bit ((u ≤ G.q x-G.p x ∧ G.q x-G.p x < v) ∧
        0 ≤ t*p x ∧ t*p x < 1)) := by
    have he (s : Set Plane) : HasRule (mark s) → HasRule (fun x => bit (x ∈ s)) := by
      have eq : (fun x => bit (x ∈ s)) = mark s := by funext x; rw [mark_apply]; rfl
      rw [eq]; exact id
    apply he {x | (u ≤ G.q x-G.p x ∧ G.q x-G.p x < v) ∧ 0 ≤ t*p x ∧ t*p x < 1}
    exact HasRule.mark ((((Coordinate.const _).le a).both (a.lt (Coordinate.const _))).both
      (((Coordinate.const _).le (h.scale t)).both ((h.scale t).lt (Coordinate.const _))))
  exact (h 0 2 _ G.first).add (h (-1) 0 _ G.second)

theorem diagonal (G : Grid) (x : Plane) (i : ℕ) :
    G.p (x - (i:ℝ) • (G.u+G.v)) = G.p x - i ∧
    G.q (x - (i:ℝ) • (G.u+G.v)) = G.q x - i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,add_smul,one_smul,← sub_sub,sub_add_eq_sub_sub,
      (G.across _).1,(G.across _).2,(G.along _).1,(G.along _).2,ih.1,ih.2]
    constructor <;> ring

def stepWidth (G : Grid) {t : ℕ} (ht : 0 < (t:ℝ)) :=
  (G.finer 0 ht).u + (G.finer 0 ht).v

theorem cut_eq (G : Grid) {t : ℕ} (ht : 0 < (t:ℝ)) :
    total (@translate t (stepWidth G ht)) (slice G t) = slice G 1 := by
  funext x
  have he (i : Fin t) :
      slice G t ((translate (stepWidth G ht) i).symm x) =
        bit (long G x ∧ 0 ≤ t*G.p x-i.val ∧ t*G.p x-i.val < 1) +
        bit (short G x ∧ 0 ≤ t*G.q x-i.val ∧ t*G.q x-i.val < 1) := by
    let y := x - (i.val:ℝ) • (stepWidth G ht)
    have hy : (translate (stepWidth G ht) i).symm x = y := by
      change -((i.val:ℝ) • stepWidth G ht)+x = _
      unfold y; rw [sub_eq_neg_add]
    have h := diagonal (G.finer 0 ht) x i.val
    have h₁ : (t:ℝ)*G.p y = t*G.p x-i.val := by
      simpa only [y,stepWidth,Grid.finer,sub_zero] using h.1
    have h₂ : (t:ℝ)*G.q y = t*G.q x-i.val := by
      simpa only [y,stepWidth,Grid.finer,sub_zero] using h.2
    have hd : G.q y-G.p y = G.q x-G.p x := by
      apply mul_left_cancel₀ ht.ne'
      rw [mul_sub,mul_sub,h₁,h₂]
      ring
    rw [hy,slice,h₁,h₂,long,short,hd]; rfl
  rw [total]
  simp_rw [he]
  rw [Finset.sum_add_distrib,MirrorRows.row_sum,MirrorRows.row_sum,slice]
  simp only [mul_nonneg_iff_of_pos_left ht,mul_lt_iff_lt_one_right ht,one_mul]

end RegularDissection.Hex
