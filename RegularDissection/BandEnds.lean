import RegularDissection.BandBorrow

/-! Centre the coordinate at the junction between the working strip
and its temporary extension. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {D A B : Set XY} {v : XY} {a p w l r : ℝ}

theorem agree.join {s : ℝ} (h : agree l s A B) (g : agree s r A B) :
    agree l r A B := by
  intro z hz
  rcases lt_or_ge z.1 s with hl|hl
  · exact h z ⟨hz.1,hl⟩
  exact g z ⟨hl,hz.2⟩

theorem from_flat {u x : List Glyph} {i j : ℕ}
    (h : Up m D (level i ++ level j) (u++x)) (hd : north ∈ D)
    (hu : u.length = i) (hx : x.length = j)
    (ha : agree 0 i (ground u) A) (hb : agree 0 j (ground x) B) :
    Reach m D (-(i:ℝ)) j flat (splice 0 (slideX (-i) A) B) := by
  have hl : level i ++ level j = level (i+j) := (List.replicate_add ..).symm
  rw [hl] at h
  have h₁ := h.reach hd
  rw [level_len] at h₁
  have h₂ := h₁.congr (ground_flat _) (agree.refl _ _ _)
  rw [Nat.cast_add] at h₂
  have he : agree 0 ((i:ℝ)+j) (ground (u++x)) (splice i A (slideX i B)) := by
    have a₁ := ground_left u x
    have a₂ := ground_right u x
    rw [hu] at a₁
    rw [hu,hx] at a₂
    exact ((a₁.trans ha).trans (agree.left _ _ _ _).symm).join
      ((a₂.trans (slide_agree hb)).trans (agree.right _ _ _ _).symm)
  have hs := (h₂.congr (agree.refl _ _ _) he).shift (-i)
  have ht : slideX (-(i:ℝ)) (slideX i B) = B := by
    ext q
    simp [slideX]
  rw [add_zero,neg_add_cancel_left,slide_flat,slide_splice,neg_add_cancel,ht] at hs
  exact hs

def Width (m : ℕ) (w : ℝ) := ∃ k : ℕ, w = (m:ℝ)*k

def Ends (m : ℕ) (D : Set XY) (a p w : ℝ) :=
  Reach m D (-p) w flat (splice 0 flat (tilted a 0)) ∧
  Reach m D (-w) p flat (splice 0 (tilted a 0) flat)

omit [NeZero m] in
theorem Width.nonneg (h : Width m w) : 0 ≤ w := by
  obtain ⟨k,rfl⟩ := h
  positivity

omit [NeZero m] in
theorem Width.add (h : Width m l) (g : Width m r) : Width m (l+r) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i+j,by push_cast; ring⟩

theorem Directions.align_right (h : Directions m D v a) (hw : Width m w)
    (hx : Width m l) :
    Reach m D (-w) 0 (tilted a (a*(-l))) (tilted a 0) := by
  obtain ⟨i,rfl⟩ := hw
  obtain ⟨j,rfl⟩ := hx
  have he := h.offset (-(m*i : ℝ)) (a*(-(m*j : ℝ))) 0 i (by
    rcases h.unit with hv|ha
    · exact .inl hv
    exact .inr ⟨j,by rw [ha]; push_cast; ring⟩)
  rwa [neg_add_cancel] at he

theorem Directions.ends (h : Directions m D v a) :
    ∃ p ≥ 0, Ends m D a p (span m) := by
  obtain ⟨k,hl,hr⟩ := h.padded 0
  have h₁ := from_flat hl.1 h.north_mem (level_len _) (ramp_len _ _ _)
    (ground_flat _) (ground_ramp _ _ _)
  have h₂ := from_flat hr.1 h.north_mem (ramp_len _ _ _) (level_len _)
    (ground_ramp _ _ _) (ground_flat _)
  rw [slide_flat] at h₁
  rw [slide_tilt,zero_add] at h₂
  have hw : Width m (span m) := ⟨m*m,by rw [span,Nat.cast_mul]⟩
  exact ⟨_,Nat.cast_nonneg _,h₁,h₂.trans ((h.align_right hw hw).paste
    (hold_flat h.north_mem _ _) (by linarith [hw.nonneg]) (Nat.cast_nonneg _))⟩

end RegularDissection.Bands
