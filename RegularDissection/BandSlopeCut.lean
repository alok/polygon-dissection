import RegularDissection.BandIncline

/-! On every leaf, translated copies of the patch encounter the same
relative starting and finishing levels. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {v : XY} {S : Set XY}

def Constant (f : Glyph) (S : Set XY) := ∃ j, ∀ p ∈ S, f p = j

def Ready (m : ℕ) [NeZero m] (v : XY) (a c d : ℝ) (S : Set XY) :=
  (∃ T : Track m v, T.patch = S) ∧
    ∀ i : Fin m, Constant (incline a c i) S ∧ Constant (incline a d i) S

theorem Cut.constants (hs : Shape S) {ι : Type*} [Fintype ι] (f : ι → Glyph) :
    Cut (fun T => ∀ i, Constant (f i) T) S := by
  have h := Cut.every (P := fun i U => Constant (f i) U) Finset.univ
    (fun i _ _ hu => Cut.glyph (f i) hu)
    (fun _ _ _ ht ⟨j,hj⟩ => ⟨j,fun p hp => hj p (ht hp)⟩) hs
  exact h.refine fun _ _ ht he => .leaf ht fun i => he i (Finset.mem_univ _)

theorem Cut.ready (m : ℕ) [NeZero m] (hv : 0 < v.1) (a c d : ℝ) :
    Cut (Ready m v a c d) unit := by
  apply (Cut.constants unit_shape (fun i : Fin m => incline a c i)).refine
  intro A hA sA hc
  apply (Cut.constants sA (fun i : Fin m => incline a d i)).refine
  intro B hB sB hd
  have hu := hB.trans hA
  apply (Cut.narrow sB hu hv).refine
  intro C hC sC hn
  have ht := Cut.every (P := fun k : Fin m => Placed (k.val • v)) Finset.univ
    (fun _ _ h s => Cut.place s (h.trans (hC.trans hu)) _)
    (fun _ _ _ h p => p.sub h) sC
  apply ht.refine
  intro D hD sD he
  rcases D.eq_empty_or_nonempty with h|hne
  · subst D; exact .empty
  have hdb := hD.trans hC
  refine .leaf sD ⟨make_track hv sD (hdb.trans hu) hne
    (fun p hp q hq => hn p (hD hp) q (hD hq)) (fun k => he k (Finset.mem_univ _)),?_⟩
  intro i
  obtain ⟨j,hj⟩ := hc i
  obtain ⟨k,hk⟩ := hd i
  exact ⟨⟨j,fun p hp => hj p (hB (hdb hp))⟩,k,fun p hp => hk p (hdb hp)⟩

namespace System
variable (R : System m)

theorem bar_change (hv : R.accepts v) {a : ℝ} (hs : a*v.1 + v.2 = 0)
    (T : Track m v) {c d : ℝ} (i : ℕ)
    (hc : Constant (incline a c i) T.patch) (hd : Constant (incline a d i) T.patch) :
    (∑ k : Fin m, R.piece (k.val • v) (i+T.col k) (incline a c (i+T.col k)) T.patch) =
      ∑ k : Fin m, R.piece (k.val • v) (i+T.col k) (incline a d (i+T.col k)) T.patch := by
  obtain ⟨j,hj⟩ := hc
  obtain ⟨l,hl⟩ := hd
  simp only [piece,T.aligned hs c i hj,T.aligned hs d i hl]
  exact R.transfer_sum hv T j l i

end System
end RegularDissection.Bands
