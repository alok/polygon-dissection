import RegularDissection.CenterChange28

open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram) {m : ℕ}

/-- For a fixed displacement between the two chosen types of vertex,
    at most m^6 physical words suffice simultaneously for all layers
    and points. The outer two labels serve only to choose incident
    edges, while the list between them consists of forward/back pairs. -/
theorem components (hm : 0 < m) (hp : G.p ∣ m) (hq : G.q ∣ m)
    (cycle : (m:ℝ)*G.t=2*Real.pi) (fine : G.costep ≤ G.s/2)
    (domain : ∀ i x, x ∈ G.S i → ‖x‖ ≤ 2*‖G.z‖)
    (covered : ∀ side i x, x ∈ G.areaAt side i →
      ∃ a : Fin m, G.incident side i x a.val)
    (l r : Bool) (u : ℂ) :
    ∃ M : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → List (ℤ × ℤ),
      ∀ i j x, x ∈ G.areaAt l i → x+u ∈ G.areaAt r j →
        (G.abstractMove l r i j u ↔
         ∃ a b c d e f : Fin m, G.incident l i x a.val ∧ G.incident r j (x+u) b.val ∧
           G.Road True a.val (x+G.foot l a.val) b.val (x+u+G.foot r b.val)
             (M a b c d e f)) := by
  have select (a b : Fin m) :=
    G.finite_menu hm hp hq cycle fine domain (u+G.foot r b.val-G.foot l a.val)
  choose M use using select
  refine ⟨M,?_⟩
  intro i j x hx hy
  constructor
  · intro p
    obtain ⟨a,h⟩ := covered l i x hx
    obtain ⟨b,k⟩ := covered r j (x+u) hy
    have id : x+G.foot l a.val+(u+G.foot r b.val-G.foot l a.val) =
        x+u+G.foot r b.val := by abel
    have cap := k.2.1
    rw [← id] at cap
    obtain ⟨c,d,e,f,w⟩ := use a b a.val b.val _ h.2.1 cap (G.transfer p h.1 k.1)
    rw [id] at w
    exact ⟨a,b,c,d,e,f,h,k,w⟩
  rintro ⟨a,b,c,d,e,f,h,k,w⟩
  refine ⟨a.val,b.val,h.1,k.1,M a b c d e f,?_⟩
  have p := w.translate_free (-x)
  rw [neg_add_cancel_left,← add_assoc,neg_add_cancel_left] at p
  exact p

end RegularDissection.Frame.Direct.Diagram
