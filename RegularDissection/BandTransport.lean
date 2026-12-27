import RegularDissection.BandMap

/-! Changes of coordinates which preserve all vertical displacements
also preserve the composition of layers. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} {D E A B A' B' : Set XY} {l r s t : ℝ}

theorem Reach.transport (h : Reach m D l r A B) (F : XY → XY)
    (hs : Function.Surjective F) (hw : ∀ p, p ∈ zone l r ↔ F p ∈ zone s t)
    (hv : ∀ p u, F (down u p) = down u (F p))
    (hp : ∀ S, Paved m D S → Paved m E (F '' S))
    (ha : ∀ p ∈ zone l r, p ∈ A ↔ F p ∈ A')
    (hb : ∀ p ∈ zone l r, p ∈ B ↔ F p ∈ B') :
    Reach m E s t A' B' := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun n hn => ?_⟩
  have he (u : ℝ) : band s t A' B' u = F '' band l r A B u := by
    ext x
    constructor
    · obtain ⟨p,rfl⟩ := hs x
      rintro ⟨hx,hx₁,hx₂⟩
      have hy := (hw p).mpr hx
      rw [← hv] at hx₂
      exact ⟨p,⟨hy,mt (ha p hy).mp hx₁,(hb (down u p) hy).mpr hx₂⟩,rfl⟩
    rintro ⟨p,⟨hx,hx₁,hx₂⟩,rfl⟩
    exact ⟨(hw p).mp hx,mt (ha p hx).mpr hx₁,by rw [← hv]; exact (hb (down u p) hx).mp hx₂⟩
  constructor
  · intro x hx hA
    obtain ⟨p,rfl⟩ := hs x
    have hy := (hw p).mpr hx
    rw [← hv]
    exact (hb (down _ p) hy).mp ((hN n hn).inside p hy ((ha p hy).mpr hA))
  rw [he]
  exact hp _ (hN n hn).paved

theorem Reach.shift (h : Reach m D l r A B) (x : ℝ) :
    Reach m D (x+l) (x+r) (slideX x A) (slideX x B) := by
  refine h.transport (·+((x,0) : XY)) (fun p => ⟨_,sub_add_cancel p _⟩) ?_ ?_
    (fun _ hs => hs.translate _) ?_ ?_
  · intro p
    simp only [zone,mem_ofPred_eq,Prod.fst_add]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  · intro p u
    ext <;> simp [down]
  · intro p _
    simp [slideX]
  intro p _
  simp [slideX]

theorem slide_flat (x : ℝ) : slideX x flat = flat := by
  ext p
  simp [slideX,flat,tilted]

theorem slide_tilt (x a c : ℝ) : slideX x (tilted a c) = tilted a (c+a*x) := by
  ext p
  simp only [slideX,tilted,mem_ofPred_eq]
  constructor <;> intro h <;> linarith

theorem slide_splice (x s : ℝ) (A B : Set XY) :
    slideX x (splice s A B) = splice (x+s) (slideX x A) (slideX x B) := by
  ext p
  simp only [slideX,splice,mem_ofPred_eq]
  simp only [show p.1-x < s ↔ p.1 < x+s by constructor <;> intro h <;> linarith]

end RegularDissection.Bands
