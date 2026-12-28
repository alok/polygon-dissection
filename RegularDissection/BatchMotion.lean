import RegularDissection.VacancyChain

/-! A closed window of second positions gives a movable first position.
The second positions may follow an arbitrary family of isometries. -/
noncomputable section
open Pentagon
namespace RegularDissection.Batch
open Unified Common
variable {α β : Type*} [Fintype α] [Fintype β] {H : Motion} {d : ℕ}
  {A : α → Motion} {B : β → Motion} {p : Weight}

theorem fixed_window (h : ∀ q, Common.position B H q d = total B q) (j : ℕ) (p : Weight) :
    total (windows B H d) (pull (H^j) p) = total (windows B H d) p := by
  induction j with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ']
    change total _ (pull H (pull (H^k) p)) = _
    have ht := move_end B H d (pull (H^k) p)
    rw [h] at ht
    exact (add_right_cancel ht).trans ih

def group (A : α → Motion) (B : β → Motion) (H : Motion) (d : ℕ) :
    α ⊕ (Fin d × β) → Motion := Sum.elim A (windows B H d)

theorem group_count (A : α → Motion) (B : β → Motion) (H : Motion) (d : ℕ) (p : Weight) :
    total (group A B H d) p = total A p + total (windows B H d) p := by
  funext x
  rw [total,Fintype.sum_sum_type]
  rfl

theorem change_first (A : α → Motion) (h : ∀ q, Common.position B H q d = total B q)
    (hp : HasRule p) (j : ℕ) :
    let F := group A B H d
    let U := total F p + total A (pull (H^j) p)
    Omits F U (total A p) ∧ Omits F U (total A (pull (H^j) p)) := by
  refine ⟨⟨_,rule_pull (H^j) hp,?_⟩,⟨p,hp,rfl⟩⟩
  rw [group_count,group_count,fixed_window h]
  ac_rfl

def turns (R : Motion) (a : ℕ) := windows (fun _ : Unit => (1 : Motion)) R a

theorem closes {R T : Motion} {a : ℕ} (ha : R^a = 1)
    (hd : ∃ k : ℕ, T * H^d = R^k * T) (p : Weight) :
    Common.position (fun i => turns R a i * T) H p d = total (fun i => turns R a i * T) p := by
  obtain ⟨k,hk⟩ := hd
  have h (q) : Common.position (fun _ : Unit => (1 : Motion)) R q a = total (fun _ : Unit => 1) q := by
    rw [Common.position,ha]
    rfl
  change total (turns R a) (pull (T * H^d) p) = total (turns R a) (pull T p)
  rw [hk]
  exact fixed_window h k (pull T p)

end RegularDissection.Batch
