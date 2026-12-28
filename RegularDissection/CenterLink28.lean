import RegularDissection.CenterRays28
noncomputable section
namespace RegularDissection.Frame.Center

theorem Path.shift {I : Type*} {E : I → I → ℂ → Prop} {R : ℝ} {i j : I} {x y : ℂ}
    (p : Path E R i x j y) (a : ℂ) : Path E (‖a‖+R) i (a+x) j (a+y) := by
  have cap {x : ℂ} (h : ‖x‖ ≤ R) := (norm_add_le a x).trans (add_le_add_right h ‖a‖)
  induction p with
  | stay h => exact .stay (cap h)
  | @go i j x y hx hy e => exact .go (cap hx) (cap hy) (by
      rwa [show a+y-(a+x)=y-x by abel])
  | rev _ r => exact r.rev
  | join _ _ r s => exact r.join s

end RegularDissection.Frame.Center
namespace RegularDissection.Frame.Direct.Diagram
open Center
variable {G : Diagram} {i j k : ℤ} {u v : ℂ}

/-- An abstract path of elementary jumps. No incidence test at the
    intermediate points and no prescribed radius. -/
def link (G : Diagram) (i j : ℤ) (u : ℂ) := ∃ R : ℝ, Path G.jump R i 0 j u

theorem link.rev (a : G.link i j u) : G.link j i (-u) := by
  obtain ⟨r,p⟩ := a
  exact ⟨_,by simpa using p.rev.shift (-u)⟩

theorem link.join (a : G.link i j u) (b : G.link j k v) : G.link i k (u+v) := by
  obtain ⟨r,p⟩ := a
  obtain ⟨s,q⟩ := b
  have w := q.shift u
  rw [add_zero] at w
  exact ⟨max r (‖u‖+s),(p.mono (le_max_left _ _)).join (w.mono (le_max_right _ _))⟩

theorem link.one (e : G.jump i j u) : G.link i j u :=
  ⟨‖u‖,.go (by simp) le_rfl (by simpa using e)⟩

variable (G)
theorem same_source (h : (G.p:ℤ) ∣ j-i) : G.link i j 0 := link.one (.inl ⟨h,rfl⟩)

theorem along (a : ℤ) (n : ℕ) :
    G.link a (a+G.q*n) (ray G.z G.t a-ray G.z G.t (a+G.q*n)) := by
  induction n with
  | zero => simpa using G.same_source (i:=a) (j:=a) (by simp)
  | succ n ih =>
    let b := a+(G.q:ℤ)*n
    have step : G.link b (b+G.q) (ray G.z G.t b-ray G.z G.t (b+G.q)) :=
      link.one (.inr ⟨b,by simp,by simp,rfl⟩)
    rw [show a+(G.q:ℤ)*↑(n+1)=b+G.q by unfold b; push_cast; ring]
    have q := ih.join step
    rwa [show ray G.z G.t a-ray G.z G.t b+(ray G.z G.t b-ray G.z G.t (b+G.q))=
      ray G.z G.t a-ray G.z G.t (b+G.q) by abel] at q

theorem shared_target {a b : ℤ} (q : (G.q:ℤ) ∣ b-a) :
    G.link a b (ray G.z G.t a-ray G.z G.t b) := by
  obtain ⟨n,h⟩ := q
  rcases le_total 0 n with pos|neg
  · have hb : b=a+G.q*n.toNat := by rw [Int.toNat_of_nonneg pos]; linarith
    rw [hb]
    exact G.along a _
  have ha : a=b+G.q*(-n).toNat := by rw [Int.toNat_of_nonneg (by omega)]; linarith
  have p := (G.along b (-n).toNat).rev
  rw [← ha,neg_sub] at p
  exact p

end RegularDissection.Frame.Direct.Diagram
