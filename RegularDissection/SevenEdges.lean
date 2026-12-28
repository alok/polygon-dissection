import RegularDissection.SevenTable
import RegularDissection.CrossOutline

/-! Soundness of the directed-edge test. No comparison of angles, order
along an edge, or simplicity of an input polygon is required. -/
noncomputable section
open scoped ComplexConjugate
namespace RegularDissection.Seven
open Glide

def val (r : ℂ) (v : V) :=
  v.a*(conj r)^2+v.b*conj r+v.c+v.d*r+v.e*r^2+v.f*r^3+v.g*r^4

def read (r : ℂ) (E : ℂ → ℂ → ℤ) (e : Seg) := E (val r e.1) (val r e.2)
def trace (r : ℂ) (E : ℂ → ℂ → ℤ) (L : List Seg) := (L.map (read r E)).sum

structure Laws (r : ℂ) (E : ℂ → ℂ → ℤ) : Prop where
  line : ∀ a w, Along E a w
  rev : ∀ a b, E a b = -E b a
  half : ∀ a b, E (-a) (-b) = E a b
  third : ∀ a b, E (r^3*a) (r^3*b) = E a b

variable {r : ℂ} {E : ℂ → ℂ → ℤ}

theorem val_add (r : ℂ) (x y : V) : val r (x.add y) = val r x + val r y := by
  simp only [val,V.add,Int.cast_add]
  ring

theorem val_times (r : ℂ) (x : V) (n : ℤ) : val r (x.times n) = n*val r x := by
  simp only [val,V.times,Int.cast_mul]
  ring

theorem val_neg (r : ℂ) (x : V) : val r x.neg = -val r x := by
  simp only [val,V.neg,Int.cast_neg]
  ring

theorem val_down (hr : r*conj r = 1) {x : V} (h : x.low) :
    r^3*val r x.down = val r x := by
  obtain ⟨ha,hb,hc⟩ := h
  simp only [val,V.down,ha,hb,hc,Int.cast_zero,zero_mul,zero_add,add_zero]
  linear_combination (x.d*r*(r*conj r+1)+x.e*r^2)*hr

theorem trace_append (r : ℂ) (E : ℂ → ℂ → ℤ) (L K : List Seg) :
    trace r E (L++K) = trace r E L + trace r E K := by simp [trace]

theorem Laws.chain_sum (h : Laws r E) (x w : V) (n : ℕ) :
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

theorem Laws.split (h : Laws r E) (s : Seg) :
    trace r E (splitEdge s) = read r E s := by
  unfold splitEdge
  dsimp only
  split
  · rename_i hi
    have eq := congrArg (val r) hi.2
    rw [val_add,val_times,Int.cast_natCast] at eq
    rw [h.chain_sum,eq,read]
  · simp [trace]

theorem Laws.lower (h : Laws r E) (hr : r*conj r = 1) (s : Seg) :
    read r E (Seven.lower s) = read r E s := by
  unfold Seven.lower
  split
  · rename_i hs
    change E (val r s.1.down) (val r s.2.down) = _
    rw [← h.third,val_down hr hs.1,val_down hr hs.2]
    rfl
  · rfl

theorem Laws.normal (h : Laws r E) (hr : r*conj r = 1) (s : Seg) :
    read r E (canon s) = read r E s := by
  have ho (e : Seg) : read r E (orient e) = read r E e := by
    unfold orient
    split
    · simp only [read,val_neg,h.half]
    · rfl
  rw [canon,ho,h.lower hr,h.lower hr]

theorem Laws.ordered (h : Laws r E) (hr : r*conj r = 1) (L : List Seg) :
    trace r E (Seven.ordered L) = trace r E L := by
  unfold Seven.ordered trace
  rw [((List.perm_insertionSort (fun x y => before x y = true) (L.map canon)).map (read r E)).sum_eq,List.map_map]
  simp only [Function.comp_def,h.normal hr]

theorem Laws.balanced (h : Laws r E) (hr : r*conj r = 1)
    {L : List Seg} (hc : cancels L = true) : trace r E L = 0 := by
  simp only [cancels,decide_eq_true_eq] at hc
  have ha (A : List Seg) : trace r E (A.map Prod.swap) = -trace r E A := by
    induction A with
    | nil => simp [trace]
    | cons s t ih =>
      simp only [trace,List.map_cons,List.sum_cons]
      change read r E s.swap + trace r E (t.map Prod.swap) = -(read r E s + trace r E t)
      rw [ih,read,read,Prod.fst_swap,Prod.snd_swap,h.rev (val r s.2)]
      abel
  have hs : trace r E (L.flatMap splitEdge) = trace r E L := by
    clear hc
    induction L with
    | nil => rfl
    | cons s t ih =>
      rw [List.flatMap_cons,trace_append,h.split,ih]
      simp [trace]
  have he := congrArg (trace r E) hc
  rw [h.ordered hr,h.ordered hr,ha,hs] at he
  omega

end RegularDissection.Seven
