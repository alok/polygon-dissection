import RegularDissection.PhaseEdge28

noncomputable section
namespace RegularDissection.Frame.Phase28.Data
variable {N : ℕ} {T : Data N} {i : ℕ} {x : ℂ} {u : Visit N}

/-- For the ordinary four-edge motion, the two edges in each pair
    have a common source. Read the physical labels modulo the ring order. -/
def physical (T : Data N) (x : ℂ) (i : ℕ) (u : Visit N) : Prop :=
  let m := T.q*T.a
  let left := { u with last := false }
  let right := { u with last := true }
  let e := T.mark left
  let l := T.mark right
  let f := (e : ZMod m) - T.jump u.slot
  let g := (l : ZMod m) - T.jump u.slot
  let p := T.atEnd left
  let a := T.ray (e % m)
  let b := T.ray f.val
  let c := T.ray g.val
  let d := T.ray (l % m)
  T.atEnd right = p-a+b-c+d ∧
  x = (if u.last then p-a+b-c else p-a) ∧
  (i : ZMod m) = (if u.last then (if u.second then g else (l : ZMod m))
    else (if u.second then f else (e : ZMod m))) ∧
  (if T.batch u.slot then u.k < (T.route u.block u.H).count u.phase (T.time u.slot)
   else u.k=0)

theorem jump_back {i m h t : ℕ} {b : Bool}
    (he : (i:ZMod m) = if b then (h:ZMod m)-t else (h:ZMod m)) :
    i+(if b then t else 0) ≡ h [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ m).mp
  cases b
  · simpa using he
  · simp only [ite_true] at he ⊢
    rw [Nat.cast_add]
    exact eq_sub_iff_add_eq.mp he

/-- Both attempted labels and the equality of the recovered endpoint to
    x plus the ray follow from the actual four-step motion, including reversal. -/
theorem physical.read (h : T.physical x i u) : T.Hit x i u := by
  rcases u with ⟨s,b,j,H,c,t,p,k⟩
  cases t <;> unfold physical at h <;> dsimp only [ite_true,Bool.false_eq_true,ite_false] at h
  · obtain ⟨_,hx,hi,hk⟩ := h
    exact ⟨jump_back hi,hx.symm,hk⟩
  · obtain ⟨hr,hx,hi,hk⟩ := h
    refine ⟨jump_back hi,?_,hk⟩
    rw [hr,add_sub_cancel_right]
    exact hx.symm

theorem same_phase (hq : 0 < T.q) {v : Visit N} (hd : separated T.a T.g u.H v.H)
    (hu : T.physical x i u) (hv : T.physical x i v)
    (hs : u.slot = v.slot) (hb : u.second = v.second) (hc : u.block = v.block) :
    u=v := one hq hd hu.read hv.read hs hb hc

end RegularDissection.Frame.Phase28.Data
