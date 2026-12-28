import RegularDissection.MotionWindows

/-! For an arbitrarily long chain the hole may be placed at any
vertex, even when the direction of a segment changes at a joint. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Common
open Unified
variable {α : Type*} [Fintype α] {F A : α → Motion} {H : Motion} {m : ℕ}

theorem chain {U X : ℕ → Weight} (l : ℕ)
    (h : ∀ i ≤ l, Omits F (U i) (X i) ∧ Omits F (U i) (X (i+1))) :
    ∃ t, t + (∑ i ∈ Finset.range l, X (i+1)) =
      (∑ i ∈ Finset.range (l+1), U i) ∧ ∀ j ≤ l+1, Omits F t (X j) := by
  induction l with
  | zero =>
    refine ⟨U 0,by simp,?_⟩
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl|rfl
    · exact (h 0 le_rfl).1
    exact (h 0 le_rfl).2
  | succ l ih =>
    obtain ⟨t,ht,hh⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨v,hv,om⟩ := (hh (l+1) le_rfl).join (h (l+1) le_rfl).1
    refine ⟨v,?_,?_⟩
    · rw [Finset.sum_range_succ,Finset.sum_range_succ U,← ht,add_left_comm,hv]
      ac_rfl
    intro j hj
    apply om
    by_cases hj' : j ≤ l+1
    · exact Or.inl (hh _ hj')
    rw [show j = l+1+1 by omega]
    exact Or.inr (h (l+1) le_rfl).2

theorem windows_chain (A : α → Motion) (H : Motion) (m l : ℕ)
    {p X : ℕ → Weight} (hp : ∀ i ≤ l, HasRule (p i))
    (hx : ∀ i ≤ l, (total A (p i) = X i ∧ position A H (p i) m = X (i+1)) ∨
      (total A (p i) = X (i+1) ∧ position A H (p i) m = X i)) :
    ∃ t, t + (∑ i ∈ Finset.range l, X (i+1)) =
      (∑ i ∈ Finset.range (l+1), segment A H m (p i)) ∧
      ∀ j ≤ l+1, Omits (windows A H m) t (X j) := by
  refine chain (U := fun i => segment A H m (p i)) l ?_
  intro i hi
  obtain ⟨a,b⟩ := endpoints A H m (hp _ hi)
  rcases hx i hi with ⟨h,k⟩|⟨h,k⟩
  · exact ⟨h ▸ a,k ▸ b⟩
  exact ⟨k ▸ b,h ▸ a⟩

end RegularDissection.Common
