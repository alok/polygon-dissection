import RegularDissection.CenterReplay28
import OddFour.Rules

open OddFour (Flat Rule)
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable {G : Diagram}

structure Polygonal (G : Diagram) : Prop where
  src : ∀ i, Rule (fun x => x ∈ G.S i)
  tgt : ∀ i, Rule (fun x => x ∈ G.B i)

theorem Polygonal.area (h : G.Polygonal) (s : Bool) (i : ℤ) :
    Rule (fun x => x ∈ G.areaAt s i) := by
  cases s
  · exact h.src i
  exact h.tgt i

theorem Polygonal.active (h : G.Polygonal) (a : ℤ) :
    Rule (fun x => G.active a x) := by
  have t := (h.tgt a).comp (Flat.id.add (Flat.const (ray G.z G.t a)))
  exact ((h.src a).both t).congr (fun _ => ⟨fun v => ⟨v.1,v.2,rfl⟩,fun v => ⟨v.1,v.2.1⟩⟩)

theorem Polygonal.read (h : G.Polygonal) (L : List (ℤ × ℤ)) :
    Rule (fun x => G.read L x) := by
  induction L with
  | nil => exact Rule.const True
  | cons e L ih =>
    have f := Flat.id.add (Flat.const (G.pairShift e))
    exact (h.active e.1).both (((h.active e.2).comp f).both (ih.comp f))

theorem Polygonal.incident (h : G.Polygonal) (l : Bool) (i a : ℤ) :
    Rule (fun x => G.incident l i x a) :=
  (Rule.const _).both ((h.active a).comp (Flat.id.add (Flat.const (G.foot l a))))

def viable (G : Diagram) (l r : Bool) (i j : ℤ) (u : ℂ)
    (a b : ℤ) (L : List (ℤ × ℤ)) (x : ℂ) :=
  G.incident l i x a ∧ G.incident r j (x+u) b ∧
  G.Road True a (x+G.foot l a) b (x+u+G.foot r b) L

theorem Polygonal.viable (h : G.Polygonal) (l r : Bool) (i j : ℤ) (u : ℂ)
    (a b : ℤ) (L : List (ℤ × ℤ)) :
    Rule (G.viable l r i j u a b L) := by
  have A := h.incident l i a
  have B := (h.incident r j b).comp (Flat.id.add (Flat.const u))
  have C := Rule.const (G.Road False a 0 b (u+G.foot r b-G.foot l a) L)
  have D := (h.read L).comp (Flat.id.add (Flat.const (G.foot l a)))
  apply (A.both (B.both (C.both D))).congr
  intro x
  have eq : x+u+G.foot r b-(x+G.foot l a) = u+G.foot r b-G.foot l a := by abel
  constructor
  · rintro ⟨s,t,q,g⟩
    refine ⟨s,t,(replay_iff s.2.1).mpr ⟨?_,g⟩⟩
    rwa [eq]
  rintro ⟨s,t,p⟩
  obtain ⟨f,g⟩ := (replay_iff s.2.1).mp p
  rw [eq] at f
  exact ⟨s,t,f,g⟩

end RegularDissection.Frame.Direct.Diagram
