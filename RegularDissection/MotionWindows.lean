import RegularDissection.Vacancies

/-! Consecutive powers of any isometry, followed by any fixed
family. A run of m+1 orbit positions leaves either end free. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Common
open Unified
variable {α I : Type*} [Fintype α] [Fintype I] {m : ℕ}
  {A : α → Motion} {H : Motion} {p : Weight}

def windows (A : α → Motion) (H : Motion) (m : ℕ) (ij : Fin m × α) : Motion :=
  A ij.2 * H^ij.1.val

def position (A : α → Motion) (H : Motion) (p : Weight) (j : ℕ) :=
  total A (pull (H^j) p)

theorem window_total (A : α → Motion) (H : Motion) (m : ℕ) (p : Weight) :
    total (windows A H m) p = ∑ j : Fin m, position A H p j.val := by
  funext x
  rw [total,Fintype.sum_prod_type,Finset.sum_apply]
  rfl

theorem windows_realize {n : ℕ} (hn : 3 ≤ n) {w : I → Weight}
    (hw : ∀ i, HasRule (w i))
    (he : (∑ i, ∑ j : Fin m, position A H (w i) j.val) =ᶠ[residual Plane] mark (Fan.frame n)) :
    CanDissect n (Fintype.card α * m) := by
  apply weighted_frame (f := windows A H m) hn (HasRule.sum hw) _ (by simp [mul_comm])
  rw [total_sum]
  simp_rw [window_total]
  exact he

theorem move_end (A : α → Motion) (H : Motion) (m : ℕ) (p : Weight) :
    total (windows A H m) (pull H p) + total A p =
      total (windows A H m) p + position A H p m := by
  have he (j : ℕ) : position A H (pull H p) j = position A H p (j+1) := by
    rw [position,position,pow_succ]
    rfl
  let f : Fin (m+1) → Weight := fun i => position A H p i.val
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [window_total,window_total,add_comm]
  simp_rw [he]
  simpa only [f,Fin.val_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last,
    show position A H p 0 = total A p by rw [position,pow_zero]; rfl] using h

def segment (A : α → Motion) (H : Motion) (m : ℕ) (p : Weight) :=
  total (windows A H m) p + position A H p m

theorem endpoints (A : α → Motion) (H : Motion) (m : ℕ) (hp : HasRule p) :
    Omits (windows A H m) (segment A H m p) (total A p) ∧
    Omits (windows A H m) (segment A H m p) (position A H p m) :=
  ⟨⟨_,rule_pull H hp,move_end A H m p⟩,⟨p,hp,rfl⟩⟩

end RegularDissection.Common
