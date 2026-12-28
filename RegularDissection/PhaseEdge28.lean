import RegularDissection.PhaseRoad28
import RegularDissection.PhaseLabels28

noncomputable section
namespace RegularDissection.Frame.Phase28

/-- Each slot is a principal move or an entire batch of corrections.
    For two batches at the end, use the first n slots for moves, followed
    by the batches at n-1 and n, even if a principal displacement vanishes. -/
structure Data (N : ℕ) where
  a : ℕ
  q : ℕ
  g : ℕ
  reference : ℕ → ℕ
  K : Fin N → ℕ
  jump : Fin N → ℕ
  ray : ℕ → ℂ
  batch : Fin N → Bool
  time : Fin N → ℕ
  reverse : ℕ → ℕ → Fin N → Bool → Bool
  route : ℕ → ℕ → Road

/-- One potential occurrence of a fixed physical edge. The slot and
    attempt are charged. The other fields will be recovered. -/
structure Visit (N : ℕ) where
  slot : Fin N
  second : Bool
  block : ℕ
  H : ℕ
  axis : Bool
  last : Bool
  phase : Cell
  k : ℕ

variable {N : ℕ}

def Data.mark (T : Data N) (u : Visit N) :=
  number (T.reference u.block) T.a T.q (T.K u.slot) T.g u.H u.axis u.last

def Data.guess (T : Data N) (i : ℕ) (s : Fin N) (b : Bool) :=
  i + if b then T.jump s else 0

def Data.finish (T : Data N) (x : ℂ) (i : ℕ) (s : Fin N) (b : Bool) :=
  x + T.ray (T.guess i s b % (T.q*T.a))

def Data.arrive (T : Data N) (u : Visit N) : Bool :=
  decide (u.last ≠ T.reverse u.block u.H u.slot u.axis)

def Data.atEnd (T : Data N) (u : Visit N) : ℂ :=
  let P := T.route u.block u.H
  let r := T.time u.slot
  if T.batch u.slot then
    P.X u.phase r (u.k + if u.last = P.flip u.phase r u.axis then 0 else 1)
  else if T.arrive u then P.X u.phase (r+1) 0 else P.X u.phase r (P.count u.phase r)

/-- The physical source of either edge in a pair equals the intrinsic
    endpoint minus the unshifted ray. The second edge has a shifted label. -/
def Data.Hit (T : Data N) (x : ℂ) (i : ℕ) (u : Visit N) : Prop :=
  T.guess i u.slot u.second ≡ T.mark u [MOD T.q*T.a] ∧
  T.atEnd u - T.ray (T.mark u % (T.q*T.a)) = x ∧
  (if T.batch u.slot then u.k < (T.route u.block u.H).count u.phase (T.time u.slot)
   else u.k=0)

namespace Data
variable {T : Data N} {x : ℂ} {i : ℕ} {u v : Visit N}

theorem Hit.endpoint (h : T.Hit x i u) : T.atEnd u = T.finish x i u.slot u.second := by
  unfold finish
  rw [show T.guess i u.slot u.second % (T.q*T.a) = T.mark u % (T.q*T.a) from h.1]
  exact sub_eq_iff_eq_add.mp h.2.1

theorem Hit.layer (h : T.Hit x i u) :
    T.reference u.block ≡ T.guess i u.slot u.second [MOD T.q] := by
  have g : T.mark u ≡ T.guess i u.slot u.second [MOD T.q] :=
    h.1.symm.of_dvd (dvd_mul_right _ _)
  exact Phase28.layer.symm.trans g

theorem Hit.read (h : T.Hit x i u) :
    let P := T.route u.block u.H
    let r := T.time u.slot
    let y := T.finish x i u.slot u.second
    if T.batch u.slot then P.ReadFold r u.axis u.last y u.phase u.k
    else P.ReadMain r (T.arrive u) y u.phase u.k := by
  have ht := h.2.2
  have he := h.endpoint.symm
  unfold atEnd at he
  dsimp only at he ⊢
  split
  · rename_i ha
    rw [ite_eq_left ha] at he ht
    exact ⟨ht,he⟩
  · rename_i ha
    rw [ite_eq_right ha] at he ht
    exact ⟨ht,he⟩

/-- At a fixed actual block, equality of the charged data suffices.
    Neither the angle, traversal direction, phase nor fold index is an input. -/
theorem one (hq : 0 < T.q) (hd : separated T.a T.g u.H v.H)
    (hu : T.Hit x i u) (hv : T.Hit x i v)
    (hs : u.slot = v.slot) (hb : u.second = v.second) (hc : u.block = v.block) :
    u=v := by
  rcases u with ⟨s,b,j,H,ax,t,p,k⟩
  rcases v with ⟨s',b',j',G,ay,t',q,l⟩
  dsimp only at hs hb hc hd
  subst s' b' j'
  have hm := hu.1.symm.trans hv.1
  obtain ⟨hH,ha,ht⟩ := read_number hq hd hm
  dsimp only at hH ha ht
  subst G ay t'
  have u' := hu.read
  have v' := hv.read
  simp only [arrive] at u' v'
  have h : p=q ∧ k=l := by
    by_cases h : T.batch s = true
    · rw [ite_eq_left h] at u' v'
      exact Road.correction _ u' v'
    · rw [ite_eq_right h] at u' v'
      exact Road.principal _ u' v'
  rw [h.1,h.2]

end Data
end RegularDissection.Frame.Phase28
