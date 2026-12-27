import RegularDissection.ArrowCount

/-! A chart for layer j is rotated to each representative of its symmetry orbit.
Marker functions may be added before passing to the actual prototype. -/
noncomputable section
open scoped Classical
open Set Pentagon Filter
namespace RegularDissection.Blocks
open Steps Wedge
variable {a b : ℕ} [NeZero a] [NeZero b]

def project (a b : ℕ) [NeZero b] : Weight →+ Weight where
  toFun := copies a b
  map_zero' := by funext x; simp [copies]
  map_add' u v := funext (copies_add u v)

def chart (a : ℕ) [NeZero a] (j : Fin b) : Weight →+ Weight where
  toFun w := copies a b (fun y => w (spin (-low a j) y))
  map_zero' := by funext x; simp [copies]
  map_add' u v := funext (copies_add (a := a) (b := b) (fun y => u (spin (-low a j) y))
    (fun y => v (spin (-low a j) y)))

theorem chart_const (w : Weight) :
    ∑ j : Fin b, chart a j w = orbit (a*b) w := by
  have hi (i : Fin a) (j : Fin b) : low a j + high b i = finProdFinEquiv (i,j) := by
    apply Fin.ext
    rw [Fin.val_add]
    change (j.val+b*0+(0+b*i.val))%(a*b) = j.val+b*i.val
    rw [Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mod_eq_of_lt]
    exact (finProdFinEquiv (i,j)).isLt
  have e₁ (i : Fin a) (j : Fin b) :
      -low a j + -high b i = -finProdFinEquiv (i,j) := by rw [← neg_add,hi]
  have e₂ (i : Fin a) (j : Fin b) :
      low a j + -high b i = finProdFinEquiv (-i,j) := by rw [← high_neg,hi]
  have h (i : Fin (a*b)) (y : Plane) :
      spin (-i) (reflectLinear y) = reflectLinear (spin i y) := (reflect_index i y).symm
  funext x
  simp only [chart,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Finset.sum_apply,copies,h,
    ← spin_add,e₁,e₂,orbit,Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm,← Fintype.sum_prod_type']
    exact Equiv.sum_comp (finProdFinEquiv.trans (Equiv.neg (Fin (a*b))))
      (fun i => w (spin i x))
  rw [Finset.sum_comm,← Fintype.sum_prod_type']
  exact Equiv.sum_comp (((Equiv.neg (Fin a)).prodCongr (Equiv.refl (Fin b))).trans finProdFinEquiv)
    (fun i => w (reflectLinear (spin i x)))

theorem chart_layer {ι : Type} [Fintype ι] (f : ι → Fin b) (P : ι → Set Plane) :
    ∑ j, chart a j (Arrows.byLayer f P j) = ∑ i, chart a (f i) (mark (P i)) := by
  simp only [Arrows.byLayer,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (f i) (Finset.mem_univ _)]
  · simp
  intro j _ hj
  simp [Ne.symm hj]

theorem chart_cover (hn : 3 ≤ a*b) {s : ℝ} (hs : 0 < s) :
    (∑ j : Fin b, chart a j (mark (K (a*b) s))) =ᶠ[residual Plane]
      mark (enlarged (a*b) s) := by
  rw [chart_const]
  have h := residual_move (A (a*b)).toIsometryEquiv
    (p := fun x => dihedralSum (a*b) (mark (Fan.half (a*b))) x = mark (Fan.frame (a*b)) x)
    (fundamental_count hn)
  filter_upwards [residual_scale (inv_ne_zero hs.ne') h] with x hx
  rw [orbit_mark hn hs]
  apply hx.trans
  rw [mark_apply,mark_apply]
  have hm : A (a*b) (s⁻¹ • x) ∈ Fan.frame (a*b) ↔ x ∈ enlarged (a*b) s := by
    change A (a*b) (s⁻¹ • x) ∈ (A (a*b)) '' OddFour.polygon (a*b) ↔
      s⁻¹ • x ∈ OddFour.polygon (a*b)
    exact (A (a*b)).injective.mem_set_image
  exact if_congr hm rfl rfl

end RegularDissection.Blocks
