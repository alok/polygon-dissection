import RegularDissection.BandEnds

/-! Repeat a block on either side of a fixed extension. Work from the
far end back to the still-flat part, so the extension is never multiplied. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {D A B : Set XY} {v : XY} {a p x w l r : ℝ}

theorem Directions.adjust (h : Directions m D v a) (hw : Width m w)
    (hl : l+w=r) (hx : ∃ j : ℤ, x = (m:ℝ)*j) :
    Reach m D l r (tilted a (a*x)) (tilted a 0) := by
  obtain ⟨i,rfl⟩ := hw
  obtain ⟨j,rfl⟩ := hx
  subst r
  apply h.offset
  rcases h.unit with hv|ha
  · exact .inl hv
  exact .inr ⟨-j,by rw [ha]; push_cast; ring⟩

omit [NeZero m] in
theorem Width.int (h : Width m w) : ∃ j : ℤ, w = (m:ℝ)*j := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,by push_cast; rfl⟩

omit [NeZero m] in
theorem Width.neg (h : Width m w) : ∃ j : ℤ, -w = (m:ℝ)*j := by
  obtain ⟨i,rfl⟩ := h.int
  exact ⟨-i,by push_cast; ring⟩

omit [NeZero m] in
theorem agree.before (hx : r ≤ x) : agree l r (splice x A B) A :=
  fun _ hp => by rw [splice,mem_ofPred_eq,ite_eq_left (hp.2.trans_le hx)]

omit [NeZero m] in
theorem agree.after (hx : x ≤ l) : agree l r (splice x A B) B :=
  fun _ hp => by rw [splice,mem_ofPred_eq,ite_eq_right (not_lt.mpr (hx.trans hp.1))]

theorem Ends.add (hw : Ends m D a p w) (ht : Ends m D a p x)
    (h : Directions m D v a) (hp : 0 ≤ p) (h₁ : Width m w) (h₂ : Width m x) :
    Ends m D a p (x+w) := by
  have hx := h₂.nonneg
  have hy := h₁.nonneg
  have hd := h.north_mem
  constructor
  · have hs := hw.1.shift x
    rw [slide_flat,slide_splice,slide_flat,slide_tilt,zero_add,add_zero] at hs
    have he := hs.trans ((hold_flat hd (x + -p) x).paste
      (h.adjust h₁ rfl h₂.int) (by linarith) (by linarith))
    have ha := ((hold_flat hd (-p) (x + -p)).congr (agree.refl _ _ _)
      (agree.before (by linarith : x + -p ≤ x)).symm).join he (by linarith) (by linarith)
    refine ha.trans (Reach.join (s := x) ?_ ?_ (by linarith) (by linarith))
    · exact ht.1.congr (agree.left _ _ _ _).symm (agree.refl _ _ _)
    exact (hold_tilt hd a 0 x (x+w)).congr (agree.right _ _ _ _).symm
      (agree.after hx).symm
  have hs := hw.2.shift (-x)
  rw [slide_flat,slide_splice,slide_flat,slide_tilt,zero_add,add_zero,
    show -x + -w = -(x+w) by ring] at hs
  have he := hs.trans ((h.adjust h₁ (by ring : -(x+w)+w = -x) h₂.neg).paste
    (hold_flat hd (-x) (-x+p)) (by linarith) (by linarith))
  have ha := he.join ((hold_flat hd (-x+p) p).congr (agree.refl _ _ _)
    (agree.after (by linarith : -x ≤ -x+p)).symm) (by linarith) (by linarith)
  refine ha.trans (Reach.join (s := -x) ?_ ?_ (by linarith) (by linarith))
  · exact (hold_tilt hd a 0 (-(x+w)) (-x)).congr (agree.left _ _ _ _).symm
      (agree.before (by linarith : -x ≤ 0)).symm
  exact ht.2.congr (agree.right _ _ _ _).symm (agree.refl _ _ _)

end RegularDissection.Bands
