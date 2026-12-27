import RegularDissection.LayerMatch

/-! One common strip width works for both possible sloping boundaries. -/
namespace RegularDissection.Tri
variable {m n : ℕ} {H : ℤ}

def Work (m n : ℕ) (H : ℤ) : Prop :=
  ∀ c : ℤ, (c ≡ 0 [ZMOD m] ∨ c ≡ -1 [ZMOD m]) → n+H ≤ c → Layout m (sloping n c)

theorem strip_width (hm : 2 ≤ m) :
    ∃ n : ℕ, 0 < n ∧ m ∣ n ∧ ∃ H : ℤ, Work m n H := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨B,hB⟩ := expand_stair (m := m) 0
  obtain ⟨D,hD⟩ := expand_stair (m := m) (-1)
  let r := B+D+1
  let w := span m * r
  have hp : 0 < span m := by
    unfold span
    have : 0 < m := by omega
    positivity
  have h : B+D+1 ≤ w := Nat.le_mul_of_pos_left _ hp
  have hd : m ∣ w := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨h₁,h₂⟩ := hB w (by omega) r
  obtain ⟨h₃,h₄⟩ := hD w (by omega) r
  obtain ⟨H,hH⟩ := match_strip hm hd h₁ h₂
  obtain ⟨K,hK⟩ := match_strip hm hd h₃ h₄
  refine ⟨w+w,by omega,dvd_add hd hd,max H K,?_⟩
  rintro c (hc|hc) h'
  · exact hH c hc (by omega)
  exact hK c hc (by omega)

theorem Work.repeat (h : Work m n H) (hd : m ∣ n) (r : ℕ) : Work m (n*r) H := by
  induction r with
  | zero =>
    intro c _ _
    rw [Nat.mul_zero]; exact panel_zero _ _ _
  | succ r ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    intro c hc h'
    have he : c-n ≡ c [ZMOD m] := by
      apply Int.modEq_iff_dvd.mpr
      rw [sub_sub_cancel]; exact_mod_cast hd
    have hl := h c hc (by omega)
    have hr := ih (c-n) (hc.imp he.trans he.trans) (by omega)
    exact panel_append hl hr (fun _ _ => ⟨rfl,rfl⟩) (fun x _ => ⟨rfl,by omega⟩)

theorem two_strips (hm : 2 ≤ m) : ∃ h : ℕ, 0 < h ∧
    Layout m (sloping h (2*h)) ∧ Layout m (sloping h (2*h-1)) := by
  obtain ⟨n,hn,hd,H,hH⟩ := strip_width hm
  let r := H.toNat+1
  let h := n*r
  have hh : H.toNat + 1 ≤ h := Nat.le_mul_of_pos_left _ hn
  have he : (2:ℤ)*h ≡ 0 [ZMOD m] := by
    apply Int.modEq_zero_iff_dvd.mpr
    exact dvd_mul_of_dvd_right (by exact_mod_cast dvd_mul_of_dvd_left hd r) _
  have hw : Work m h H := hH.repeat hd r
  exact ⟨h,by omega,hw _ (.inl he) (by omega),hw _ (.inr (by simpa using he.sub_right 1)) (by omega)⟩

end RegularDissection.Tri
