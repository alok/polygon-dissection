import RegularDissection.HookRows

/-! Membership in the entire layer, checked on the two planes of
integer indices. No area argument or assumption of disjointness. -/
noncomputable section
namespace RegularDissection.Hex

theorem inside {s : ℕ} {c : Code} (h : valid c = true) (ha : sector s c) :
    inBand (s+3) c ∧ ¬ inBand s c := by
  have hv := of_decide_eq_true h
  unfold sector first second at ha
  unfold inBand
  omega

theorem apart {s : ℕ} {c : Code} (h : valid c = true) (ha : sector s c) :
    ¬ sector s (cyc c) ∧ ¬ sector s (cyc (cyc c)) := by
  have hv := of_decide_eq_true h
  simp only [sector,first,second,cyc] at ha ⊢
  omega

theorem next_valid {c : Code} (h : valid c = true) : valid (cyc c) = true := by
  have hv := of_decide_eq_true h
  apply decide_eq_true
  simp only [cyc]
  omega

theorem next_band (s : ℕ) (c : Code) : inBand s (cyc c) ↔ inBand s c := by
  unfold inBand cyc
  tauto

set_option maxHeartbeats 1200000 in
theorem hit {s : ℕ} {c : Code} (h : valid c = true) (h₁ : inBand (s+3) c) (h₂ : ¬ inBand s c) :
    sector s c ∨ sector s (cyc c) ∨ sector s (cyc (cyc c)) := by
  have hv := of_decide_eq_true h
  simp only [inBand] at h₁ h₂
  simp only [sector,first,second,cyc]
  omega

theorem ring_eq (s : ℕ) {c : Code} (h : valid c = true) :
    bandCount (s+3) c =
    bandCount s c + (bit (sector s c) + bit (sector s (cyc c)) + bit (sector s (cyc (cyc c)))) := by
  have h' := next_valid h
  have ht := inside (s := s) h
  have ht' := inside (s := s) h'
  have ht'' := inside (s := s) (next_valid h')
  simp only [next_band] at ht' ht''
  have hs : inBand s c → inBand (s+3) c := by unfold inBand; omega
  have hw := hit (s := s) h
  have hp := apart (s := s) h
  have hq := apart (s := s) h'
  have he : bit (sector s c) + bit (sector s (cyc c)) + bit (sector s (cyc (cyc c))) =
      bit ((sector s c ∨ sector s (cyc c)) ∨ sector s (cyc (cyc c))) := by
    have hab : bit (sector s c ∨ sector s (cyc c)) =
        bit (sector s c) + bit (sector s (cyc c)) :=
      split_bit Iff.rfl (fun h => (hp h.1).1 h.2)
    rw [← hab]
    symm
    apply split_bit Iff.rfl
    rintro ⟨ha|hb,hc⟩
    · exact (hp ha).2 hc
    exact (hq hb).1 hc
  rw [he,bandCount,bandCount]
  apply split_bit
  · constructor
    · intro hx
      by_cases hi : inBand s c
      · exact Or.inl hi
      exact Or.inr (or_assoc.mpr (hw hx hi))
    rintro (hi|((ha|hb)|hc))
    · exact hs hi
    · exact (ht ha).1
    · exact (ht' hb).1
    exact (ht'' hc).1
  rintro ⟨hi,(ha|hb)|hc⟩
  · exact (ht ha).2 hi
  · exact (ht' hb).2 hi
  exact (ht'' hc).2 hi

theorem enlarge {n : ℕ} (h : Copies (n^2) (bandCount n)) :
    Copies ((n+3)^2) (bandCount (n+3)) := by
  have hs := sector_rows n
  have t := h.add ((hs.add hs.rotate).add hs.rotate.rotate)
  rw [show (n+3)^2 = n^2+(2*n+3+(2*n+3)+(2*n+3)) by ring]
  exact t.congr (fun c hc => (ring_eq n hc).symm)

theorem packed (n : ℕ) (hn : 2 ≤ n) (h4 : n ≠ 4) : Copies (n^2) (bandCount n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hl : 7 < n
    · obtain ⟨d,rfl⟩ : ∃ d, n = d+3 := ⟨n-3,by omega⟩
      exact enlarge (ih d (by omega) (by omega) (by omega))
    have h₂ : Copies (2^2) (bandCount 2) := Copies.table base2_checked
    have h₃ := enlarge (n := 0) Copies.zero
    rcases (by omega : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7) with rfl|rfl|rfl|rfl|rfl
    · exact h₂
    · exact h₃
    · exact enlarge h₂
    · exact enlarge h₃
    exact Copies.table base7_checked

end RegularDissection.Hex
