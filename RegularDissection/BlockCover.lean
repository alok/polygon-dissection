import RegularDissection.RotatePairs
import RegularDissection.PairedWedge
import RegularDissection.WedgeOrbit

/-! Lifting the half-triangle pairs along one representative of each layer. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Blocks.Wedge
open Steps
variable {a b N L k : ℕ} [NeZero a] [NeZero b] {s : ℝ}

private theorem flatten (f : Fin b → Fin (a*b)) (hf : Function.Injective (layer a b ∘ f))
    (w : Fin (a*b) → ZMod 2) :
    ∑ i : Fin a, ∑ j : Fin b, w (f j + -high b i) = ∑ i, w i := by
  let F : Fin a × Fin b → Fin (a*b) := fun p => f p.2 + -high b p.1
  have h : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp⟩
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    change f j + -high b i = f j' + -high b i' at he
    have hj : j = j' := hf (by simpa using congrArg (layer a b) he)
    subst j'
    rw [high_injective (neg_injective (add_left_cancel he))]
  simpa only [Fintype.sum_prod_type,Equiv.ofBijective_apply,F] using
    Equiv.sum_comp (Equiv.ofBijective F h) w

def lift (a b : ℕ) [NeZero a] [NeZero b] (w : Signal) : Signal :=
  ∑ j : Fin b, push (spin (low a j)).toIsometryEquiv w

theorem copies_lift (w : Signal) : copies a b (lift a b w) = orbit (a*b) w := by
  funext x
  have sym (i : Fin (a*b)) (y : Plane) : (spin i).toIsometryEquiv.symm y = spin (-i) y :=
    (spin i).toIsometryEquiv.symm_apply_eq.mpr (spin_spin_neg i y).symm
  have flip (i : Fin (a*b)) (y : Plane) :
      spin (-i) (reflectLinear y) = reflectLinear (spin i y) := (reflect_index i y).symm
  simp only [copies,lift,Finset.sum_apply,push,sym,flip,← spin_add,orbit,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·)
    (flatten (a := a) (b := b) (fun j => -low a j) (by intro i j h; simpa using h)
      (fun i => w (spin i x)))
    (flatten (a := a) (b := b) (low a) (by intro i j h; simpa using h)
      (fun i => w (reflectLinear (spin i x))))

theorem paired_cover (hn : 3 ≤ a*b) (hs : 0 < s) (he : s = 4*(L:ℝ)*N*k) :
    ∃ w, Paired (a*b) N L k (enlarged (a*b) s) w ∧
      copies a b w =ᶠ[residual Plane] ink (enlarged (a*b) s) := by
  refine ⟨lift a b (ink (K (a*b) s)),?_,?_⟩
  · exact Paired.sum fun j : Fin b => (paired hn hs he).rotate (low a j)
  rw [copies_lift]
  exact cover hn hs

end RegularDissection.Blocks.Wedge
