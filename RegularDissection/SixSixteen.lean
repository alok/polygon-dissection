import RegularDissection.StarData
import RegularDissection.StarFold
import RegularDissection.StarShift

/-! For every positive t, a single prototype with the same 12t + 4t
prescribed placements. The two/three-level rule is uniform from n=12. -/
noncomputable section
namespace RegularDissection
namespace Stars

theorem fill {a : ℕ} [NeZero a] (ha : Even a) (hn : 3 ≤ a*3) :
    tile a (axesGrid hn) (mark (Fan.half (a*3))) := by
  have hm : a*3 = 6 ∨ a*3 = 12 ∨ 18 ≤ a*3 := by
    obtain ⟨j,hj⟩ := ha
    omega
  rcases hm with h₆|h₀
  · exact hex hn ha h₆ one_table
  have h : Frequency (gap (a*3)) := by
    rcases h₀ with h|h
    · rw [h]
      exact twelve_frequency
    exact long_frequency h
  obtain ⟨hd,hd',m,z,η,hne,hs,h₁,h₂⟩ := h
  have H := axes ha hn true (by simp)
  exact fold_seed hn hne (H.half short_tables hs hd hd' h₁ h₂)

end Stars

theorem six_sixteen (t : ℕ) (ht : 0 < t) : CanDissect (6*t) (16*t) := by
  let _ : NeZero (2*t) := ⟨by omega⟩
  exact Residues.sixteen ht (Stars.fill (a := 2*t) ⟨t,by omega⟩ (by omega))

end RegularDissection
