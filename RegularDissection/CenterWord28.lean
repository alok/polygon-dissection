import RegularDissection.CenterRoad28

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
open Center
variable (G : Diagram) {i j : ℤ} {x y : ℂ}

theorem repeat_core (p : Path G.jump (1.5*G.s) i x j y) :
    ∃ L, ∀ a : ℂ, ‖a‖ ≤ G.s/2 → G.Road True i (a+x) j (a+y) L := by
  have cap {u v : ℂ} (a : ‖u‖ ≤ G.s/2) (b : ‖v‖ ≤ 1.5*G.s) : ‖u+v‖ ≤ 2*G.s := by
    linarith only [norm_add_le u v,a,b]
  induction p with
  | stay h =>
    exact ⟨[],fun _ ha => .stay (by simp) (fun _ => G.disk _ _ (cap ha h))⟩
  | @go i j x y hx hy e =>
    rcases e with ⟨h,z⟩|⟨b,l,r,d⟩
    · obtain rfl := sub_eq_zero.mp z
      exact ⟨[],fun _ ha => .stay h (fun _ => G.disk _ _ (cap ha hx))⟩
    refine ⟨[(b,b+G.q)],?_⟩
    intro a ha
    have eq : a+x+ray G.z G.t b=a+y+ray G.z G.t (b+G.q) := by
      linear_combination -d
    refine .pair l r (by simp) eq (fun _ => ⟨G.core_edge b (cap ha hx),?_⟩)
    rw [eq]
    exact G.core_edge _ (cap ha hy)
  | rev _ h =>
    obtain ⟨L,f⟩ := h
    exact ⟨_,fun a ha => (f a ha).back⟩
  | join _ _ f g =>
    obtain ⟨L,f⟩ := f
    obtain ⟨M,g⟩ := g
    exact ⟨_,fun a ha => (f a ha).join (g a ha)⟩

/-- Choose one word for every translate of the given displacement, without
    assuming a bound on the original word or on the number of layers. -/
theorem word (fq : ‖G.z‖*(G.q*G.t) ≤ G.s/2) (fp : G.step ≤ 1/2)
    {u : ℂ} (link : G.link i j u) (small : ‖u‖ ≤ G.s/2) :
    ∃ L, ∀ a : ℂ, ‖a‖ ≤ G.s/2 → G.Road True i a j (a+u) L := by
  obtain ⟨r,p⟩ := link
  obtain ⟨f,b⟩ := G.fan fq fp
  have q := f.confine (R:=1.5*G.s) (.inl ⟨by linarith,by linarith⟩) p
    (by rw [norm_zero]; linarith [G.hs]) (by linarith [G.hs])
  simpa only [add_zero] using G.repeat_core q

end RegularDissection.Frame.Direct.Diagram
