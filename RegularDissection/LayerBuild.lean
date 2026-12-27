import RegularDissection.LayerTiles

/-! Realize all column calculations and normalize the floor to zero. -/
namespace RegularDissection.Tri
variable {m n : ℕ} {u v : Word}

theorem Play.realized (h : Play m u v) (hm : 2 ≤ m) : Realized m u v := by
  induction h with
  | refl => exact .refl _ _
  | trans _ _ ih ih' => exact ih.trans ih' (by omega)
  | join _ _ ih ih' => exact ih.join ih'
  | residue he => exact .residue he
  | block => exact .block (by omega) _ _
  | flat => exact .flat hm _
  | slope => exact .slope hm _
  | flip _ ih => exact ih.flip

theorem Play.raised (h : Play m (blank n) u) (hm : 2 ≤ m) :
    ∃ g : Height, Profile m u g ∧ (∀ x, Col n x → 0 ≤ g x) ∧ Layout m (panel n 0 g) := by
  obtain ⟨_,f,g,hf,hg,hfg,hl⟩ := h.realized hm
  rw [blank_length] at hfg hl
  obtain ⟨r,hd,hf'⟩ := raise_to (by omega : 0 < m) n 0 f
  have he : ∀ x, Col n x → (0:ℤ) ≡ f x+r [ZMOD m] := by
    intro x hx
    exact (Profile.constant m n 0).matching (hf.shift hd) x (by simpa using hx)
  have hn x hx := add_le_add_left (hfg x hx) r
  refine ⟨_,hg.shift hd,fun x hx => (hf' x hx).trans (hn x hx),?_⟩
  exact panel_split (g := fun x => f x+r) (fun x hx => ⟨hf' x hx,hn x hx⟩)
    (vertical (by omega) fun x hx => ⟨hf' x hx,he x hx⟩) (panel_shift _ hl)

end RegularDissection.Tri
