import RegularDissection.WholeMoves
import RegularDissection.PairTable

noncomputable section
open scoped ComplexConjugate
namespace RegularDissection.Whole
open Seven Glide

structure Rules (r : ℂ) (o : Bool) (E : ℂ → ℂ → ℤ) : Prop where
  line : ∀ a w, Along E a w
  rev : ∀ a b, E a b = -E b a
  evenTurn : ∀ a b, E (r^2*a) (r^2*b) = E a b
  other : ∀ a b, E (-(if o then r else 1)*a) (-(if o then r else 1)*b) = E a b

variable {r : ℂ} {o : Bool} {E : ℂ → ℂ → ℤ}

theorem Rules.chain_sum (h : Rules r o E) (x w : V) (n : ℕ) :
    trace r E (chain x w n) = E (val r x) (val r x + n*val r w) := by
  induction n generalizing x with
  | zero =>
    have hx := h.rev (val r x) (val r x)
    simp [trace,chain]; omega
  | succ n ih =>
    rw [chain]
    simp only [trace,List.map_cons,List.sum_cons]
    change E (val r x) (val r (x.add w)) + trace r E (chain (x.add w) w n) = _
    rw [ih,val_add,Nat.cast_succ,show val r x + val r w + n*val r w =
      val r x + ((n:ℂ)+1)*val r w by ring]
    exact h.line (val r x) (val r w) _ _ _ ⟨0,by simp⟩ ⟨1,by simp⟩ ⟨n+1,by push_cast; rfl⟩

theorem Rules.split (h : Rules r o E) (s : Seg) :
    trace r E (splitEdge s) = Seven.read r E s := by
  unfold splitEdge
  dsimp only
  split
  · rename_i hi
    have eq := congrArg (val r) hi.2
    rw [val_add,val_times,Int.cast_natCast] at eq
    rw [h.chain_sum,eq,Seven.read]
  · simp [trace]

theorem val_pair (hr : r*conj r = 1) {x : V} (h : x.a = 0 ∧ x.b = 0) :
    r^2*val r (dropTwo x) = val r x := by
  simp only [val,dropTwo,h.1,h.2,Int.cast_zero,zero_mul,zero_add,add_zero]
  linear_combination (x.c*(r*conj r+1)+x.d*r)*hr

theorem val_single (hr : r*conj r = 1) {x : V} (h : x.a = 0) :
    r*val r (dropOne x) = val r x := by
  simp only [val,dropOne,h,Int.cast_zero,zero_mul,zero_add,add_zero]
  linear_combination (x.b*conj r+x.c)*hr

theorem Rules.step (h : Rules r o E) (hr : r*conj r = 1) (s : Seg) :
    Seven.read r E (pairStep s) = Seven.read r E s := by
  unfold pairStep
  split
  · rename_i hs
    change E (val r (dropTwo s.1)) (val r (dropTwo s.2)) = _
    rw [← h.evenTurn,val_pair hr hs.1,val_pair hr hs.2]
    rfl
  · rfl

theorem Rules.reduce (h : Rules r o E) (hr : r*conj r = 1) (s : Seg) :
    Seven.read r E (normal o s) = Seven.read r E s := by
  have hv (t : Seg) : Seven.read r E (if o then negStep t else orient t) = Seven.read r E t := by
    have ha := h.other
    cases o
    · simp only [Bool.false_eq_true,ite_false,neg_one_mul] at ha ⊢
      unfold orient
      split
      · simp only [Seven.read,val_neg,ha]
      · rfl
    · simp only [ite_true] at ha ⊢
      unfold negStep
      split
      · rename_i hs
        simp only [Seven.read,val_neg]
        rw [← ha,neg_mul_neg,neg_mul_neg,val_single hr hs.1,val_single hr hs.2]
      · rfl
  rw [normal,hv,h.step hr,h.step hr,h.step hr]

theorem partition_trace (r : ℂ) (E : ℂ → ℂ → ℤ) (f : Seg → Bool) (L : List Seg) :
    trace r E (L.filter f) + trace r E (L.filter (fun x => !f x)) = trace r E L := by
  induction L with
  | nil => simp [trace]
  | cons x l ih =>
    unfold trace at ih ⊢
    cases hf : f x <;> simp [hf] <;> omega

theorem arranged (r : ℂ) (E : ℂ → ℂ → ℤ) (n : ℕ) (L : List Seg) :
    trace r E (arrange n L) = trace r E L := by
  induction n generalizing L with
  | zero =>
    rw [arrange]
    exact ((List.perm_insertionSort (fun x y => before x y = true) L).map (Seven.read r E)).sum_eq
  | succ j ih => rw [arrange,trace_append,ih,ih,partition_trace]

theorem Rules.ordered (h : Rules r o E) (hr : r*conj r = 1) (L : List Seg) :
    trace r E (sorted o L) = trace r E L := by
  rw [sorted,arranged]
  simp only [trace,List.map_map,Function.comp_def,h.reduce hr]

theorem Rules.balanced (h : Rules r o E) (hr : r*conj r = 1)
    {L : List Seg} (hc : cancel o L = true) : trace r E L = 0 := by
  simp only [cancel,decide_eq_true_eq] at hc
  have hs : trace r E (L.flatMap splitEdge) = trace r E L := by
    clear hc
    induction L with
    | nil => rfl
    | cons s t ih =>
      rw [List.flatMap_cons,trace_append,h.split,ih]
      simp [trace]
  have he := congrArg (trace r E) hc
  rw [h.ordered hr,h.ordered hr,Seven.read_flip h.rev,hs] at he
  omega

end RegularDissection.Whole
