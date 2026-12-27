import RegularDissection.Padded

/-! Lift every abstract word identity to two directed plays. The fixed
number of auxiliary columns can be placed at either end. -/
namespace RegularDissection.Tri
variable {m : ℕ} {u v : Word}

theorem Rel.realize (hm : 0 < m) (h : Rel m u v) : Padded m u v ∧ Padded m v u := by
  induction h with
  | refl u => exact ⟨.refl _,.refl _⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ⟨ih.1.trans ig.1,ig.2.trans ih.2⟩
  | join _ _ ih ig => exact ⟨ih.1.join ig.1,ih.2.join ig.2⟩
  | residue he => exact ⟨.of_play (.residue he),.of_play (.residue he.symm)⟩
  | power i => exact ⟨.erase i,.insert i⟩
  | flat i =>
    refine ⟨Padded.cancel_left hm _ (.of_play (.flat i)),?_⟩
    have h := (Play.flat (m := m) (-i)).flip
    rw [dual_append,dual_append] at h
    have h₁ : dual [-i-1,-i+1] = [i-1,i+1] := by simp [dual]; omega
    have h₂ : dual [-i,-i] = [i,i] := by simp [dual]
    rw [h₁,h₂] at h
    exact Padded.cancel_right hm _ (.of_play h)
  | slope i =>
    refine ⟨Padded.cancel_right hm _ (.of_play (.slope i)),?_⟩
    have h := (Play.slope (m := m) (1-i)).flip
    rw [dual_append,dual_append] at h
    have h₁ : dual [1-i+1,1-i-2] = [i+1,i-2] := by simp [dual]; omega
    have h₂ : dual [1-i,1-i-1] = [i,i-1] := by simp [dual]
    rw [h₁,h₂] at h
    exact Padded.cancel_left hm _ (.of_play h)

theorem Padded.equal (h : Padded m u v) (hm : 0 < m) (hl : u.length = v.length) :
    ∃ k, Play m (reserve m k ++ u) (reserve m k ++ v) ∧
      Play m (u ++ reserve m k) (v ++ reserve m k) := by
  obtain ⟨k,l,h⟩ := h
  have he := h.length
  rw [List.length_append,List.length_append,reserve_len,reserve_len,hl] at he
  have hkl := Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel he)
  subst l
  exact ⟨k,h,(Play.slide m u k).1.trans (h.trans (Play.slide m v k).2)⟩

theorem stair_play (m : ℕ) [NeZero m] (i : ℤ) :
    ∃ k, Play m (reserve m k ++ List.replicate (span m) 0) (reserve m k ++ stair i (span m)) ∧
      Play m (List.replicate (span m) 0 ++ reserve m k) (stair i (span m) ++ reserve m k) := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hz : Rel m (List.replicate (span m) 0) [] := by
    apply Columns.eq.mp
    rw [Columns.read_nil,Columns.read_replicate,span,Nat.mul_comm (3*m),pow_mul,Columns.power,one_pow]
  exact ((hz.trans (stair_empty m i).symm).realize hm).1.equal hm (by simp)

end RegularDissection.Tri
