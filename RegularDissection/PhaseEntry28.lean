import RegularDissection.PhasePrice28

open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Phase28

/-- Reverse the entrance from its cell representative. Different lattice lifts
    of one phase can have genuinely different correction paths. -/
def withRoad (T : Data 1) (P : Road) : Data 1 :=
  { T with route := fun _ _ => P, batch := fun _ => true, time := fun _ => 0 }

def originClass (T : Data 1) (u : Visit 1) (P : Road) : Prop :=
  P.g = (T.route u.block u.H).g ∧ P.origin = (T.route u.block u.H).origin

variable {T : Data 1} {P Q : Road} {x : ℂ} {i : ℕ} {u v : Visit 1}

theorem entry_residue (h : (withRoad T P).physical x i u) :
    Residue P.g (T.finish x i u.slot u.second - P.origin) u.phase := by
  have a : P.ReadFold 0 u.axis u.last (T.finish x i u.slot u.second) u.phase u.k :=
    h.read.read
  obtain ⟨hk,he⟩ := a
  rw [he]
  have b : u.k + (if u.last = P.flip u.phase 0 u.axis then 0 else 1) ≤ P.count u.phase 0 := by
    split <;> omega
  simpa [travel28] using P.back u.phase 0 _ b

theorem entry_group (hq : 0 < T.q) (hd : separated T.a T.g u.H v.H)
    (hu : (withRoad T P).physical x i u) (hv : (withRoad T Q).physical x i v)
    (gu : originClass T u P) (gv : originClass T v Q)
    (hb : u.second=v.second) (hc : u.block=v.block) :
    u.H=v.H ∧ u.axis=v.axis ∧ u.last=v.last ∧ u.phase=v.phase := by
  have hs : u.slot = v.slot := Subsingleton.elim _ _
  have m : T.guess i u.slot u.second ≡ T.mark u [MOD T.q*T.a] := hu.read.1
  have n : T.guess i v.slot v.second ≡ T.mark v [MOD T.q*T.a] := hv.read.1
  rw [hs,hb] at m
  have he := m.symm.trans n
  unfold Data.mark at he
  rw [hc,hs] at he
  obtain ⟨hh,ha,ht⟩ := read_number hq hd he
  have a := entry_residue hu
  have b := entry_residue hv
  rw [hs,hb,gu.1,gu.2,hc,hh] at a
  rw [gv.1,gv.2] at b
  exact ⟨hh,ha,ht,a.unique b⟩

/-- A fixed reading fixes a target layer before any centre is selected. -/
theorem entry_layer (hu : (withRoad T P).physical x i u)
    (hv : (withRoad T Q).physical x i v) (hb : u.second=v.second) :
    T.reference u.block ≡ T.reference v.block [MOD T.q] := by
  have a : T.reference u.block ≡ T.guess i u.slot u.second [MOD T.q] := hu.read.layer
  have b : T.reference v.block ≡ T.guess i v.slot v.second [MOD T.q] := hv.read.layer
  rw [Subsingleton.elim u.slot v.slot,hb] at a
  exact a.trans b.symm

variable {α : Type*} {S : Finset α} {event : α → Visit 1} {path : α → Road}
    {arc : ℂ → ℕ → ℝ} {R d : ℝ}

structure Entry (T : Data 1) (x : ℂ) (i : ℕ) (S : Finset α)
    (event : α → Visit 1) (path : α → Road) (arc : ℂ → ℕ → ℝ) (R d : ℝ) : Prop where
  qpos : 0 < T.q
  hit : ∀ u ∈ S, (withRoad T (path u)).physical x i (event u)
  common : ∀ u ∈ S, originClass T (event u) (path u)
  angles : ∀ u ∈ S, ∀ v ∈ S, separated T.a T.g (event u).H (event v).H
  near : ∀ u ∈ S, |arc ((withRoad T (path u)).atEnd (event u)) (event u).block| ≤ R
  gap : ∀ u ∈ S, ∀ v ∈ S,
    T.reference (event u).block ≡ T.reference (event v).block [MOD T.q] →
    (event u).block ≠ (event v).block →
    (withRoad T (path u)).atEnd (event u) = (withRoad T (path v)).atEnd (event v) →
    d ≤ |arc ((withRoad T (path u)).atEnd (event u)) (event u).block -
      arc ((withRoad T (path v)).atEnd (event v)) (event v).block|

def tag (e : Visit 1) := (e.second,e.block,e.H,e.phase)

namespace Entry
variable (g : Entry T x i S event path arc R d)
include g

theorem classes (hr : 0 ≤ R) (hd : 0 < d) (b : Bool) :
    let U := (S.filter (fun u => (event u).second=b)).image (fun u => tag (event u))
    (U.card:ℝ)*d ≤ 2*R+d := by
  let y := T.finish x i 0 b
  have hy (u) (hu : u ∈ S) (hb : (event u).second=b) :
      (withRoad T (path u)).atEnd (event u) = y := by
    rw [(g.hit u hu).read.endpoint]
    change T.finish x i (event u).slot (event u).second = y
    rw [Subsingleton.elim (event u).slot 0,hb]
  apply line (fun t : Bool × ℕ × ℕ × Cell => arc y t.2.1) hd (show 0 ≤ 2*R by linarith)
  · intro a ha c hc hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
    obtain ⟨hu,hb⟩ := mem_filter.mp hu
    obtain ⟨hv,hb'⟩ := mem_filter.mp hv
    have eq := hb.trans hb'.symm
    have ne : (event u).block ≠ (event v).block := by
      intro he
      obtain ⟨hh,_,_,hp⟩ := entry_group g.qpos (g.angles u hu v hv)
        (g.hit u hu) (g.hit v hv) (g.common u hu) (g.common v hv) eq he
      apply hn
      unfold tag
      rw [eq,he,hh,hp]
    have h := g.gap u hu v hv (entry_layer (g.hit u hu) (g.hit v hv) eq) ne
      ((hy u hu hb).trans (hy v hv hb').symm)
    rw [hy u hu hb,hy v hv hb'] at h
    exact h
  · intro a ha c hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
    obtain ⟨hu,hb⟩ := mem_filter.mp hu
    obtain ⟨hv,hb'⟩ := mem_filter.mp hv
    have h := g.near u hu
    have h' := g.near v hv
    rw [hy u hu hb] at h
    rw [hy v hv hb'] at h'
    change arc y (event u).block-arc y (event v).block ≤ 2*R
    linarith only [(abs_le.mp h).2,(abs_le.mp h').1]

end Entry
end RegularDissection.Frame.Phase28
