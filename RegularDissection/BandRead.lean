import RegularDissection.BandCharge

/-! Read a band from its individual contributions. -/
noncomputable section
namespace RegularDissection.Bands.System
variable {m : ℕ} [NeZero m] (R : System m)

theorem read_sum (i : ℕ) {n : ℕ} (a : Fin n → Glyph) :
    R.embed (∑ j, R.value (i+j.val) (a j)) = R.carry i (List.ofFn a) := by
  induction n generalizing i with
  | zero => simp [Moves.carry_nil]
  | succ n ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ,R.carry_cons,embed_add,embed_value]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    have he (j : Fin n) : i+(j.val+1) = i+1+j.val := by omega
    simp_rw [he]
    rw [ih]

theorem change_sum (i : ℕ) {n : ℕ} {a b : Fin n → Glyph}
    (h : R.act (List.ofFn a) (List.ofFn b)) :
    (∑ j, R.value (i+j.val) (a j)) = ∑ j, R.value (i+j.val) (b j) := by
  apply R.embed_injective
  rw [read_sum,read_sum,R.carry_eq h]

theorem constant_sum (i : ℕ) (a : Glyph) : (∑ j : Fin m, R.value (i+j.val) a) = 0 := by
  have h : R.act (List.ofFn (fun _ : Fin m => a)) (List.ofFn (fun _ : Fin m => (0 : Glyph))) := by
    simpa [List.ofFn_const] using R.same a 0
  simpa using R.change_sum i h

theorem recover_sum {n : ℕ} {a b : Fin n → Glyph}
    (h : (∑ j, R.value j.val (a j)) = ∑ j, R.value j.val (b j)) :
    R.read (List.ofFn a) = R.read (List.ofFn b) := by
  have he := congrArg R.embed h
  have hx (f : Fin n → Glyph) :
      R.embed (∑ j, R.value j.val (f j)) = R.carry 0 (List.ofFn f) := by simpa using R.read_sum 0 f
  rw [hx,hx] at he
  simpa [Moves.carry] using he

theorem track_sum {v : XY} (T : Track m v) (h : ℤ) (i : ℕ) :
    (∑ j : Fin T.width, R.value (i+j.val) (T.band j.val h)) =
      ∑ k, R.value (i+T.col k) (T.dot k h) := by
  have eq (j : Fin T.width) : R.value (i+j.val) (T.band j.val h) =
      ∑ k, R.value (i+j.val) (T.part j.val k h) :=
    R.value_sum (f := fun k => T.part j.val k h)
      (fun _ _ hk => T.part_apart _ hk _ _) _ _
  simp_rw [eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single_of_mem (⟨T.col k,T.col_lt k⟩ : Fin T.width) (Finset.mem_univ _)]
  · simp [Track.part]
  intro j _ hj
  have he : T.col k ≠ j.val := fun h => hj (Fin.ext h.symm)
  simp [Track.part,he]

theorem transfer_sum {v : XY} (hv : R.accepts v) (T : Track m v) (h g : ℤ) (i : ℕ) :
    (∑ k, R.value (i+T.col k) (T.dot k h)) =
      ∑ k, R.value (i+T.col k) (T.dot k g) := by
  rw [← R.track_sum,← R.track_sum]
  exact R.change_sum i (hv T h g)

end RegularDissection.Bands.System
