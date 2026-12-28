import RegularDissection.Placements

/-! Work modulo the even rotations of an even polygon. In both cases
r² is available. The second generator is −1 for even half-size,
and −r for odd half-size. -/
namespace RegularDissection.Whole
open Seven

def three : List Placement := [⟨base,0,false,0⟩,⟨once,1,false,0⟩,⟨plus,0,false,2⟩]

def rim (k : ℤ) : List Seg :=
  [(⟨0,0,0,k,0,0,0⟩,⟨0,0,k,0,0,0,0⟩),
   (⟨0,0,0,0,k,0,0⟩,⟨0,0,0,k,0,0,0⟩)]

def perimeter (Q : List Tr) (k : ℤ) := table three Q ++ rim k

def dropTwo (x : V) : V := ⟨x.c,x.d,x.e,x.f,x.g,0,0⟩
def dropOne (x : V) : V := ⟨x.b,x.c,x.d,x.e,x.f,x.g,0⟩

def pairStep (s : Seg) : Seg :=
  if (s.1.a = 0 ∧ s.1.b = 0) ∧ (s.2.a = 0 ∧ s.2.b = 0)
  then (dropTwo s.1,dropTwo s.2) else s

def negStep (s : Seg) : Seg :=
  if s.1.a = 0 ∧ s.2.a = 0 then ((dropOne s.1).neg,(dropOne s.2).neg) else s

def normal (oddSize : Bool) (s : Seg) :=
  let t := pairStep (pairStep (pairStep s))
  if oddSize then negStep t else orient t

/- Sort small sublists. An index collision cannot turn an inequality into
an equality, since we compare the full lists of ordered pairs of vectors. -/
def bit (j : ℕ) (s : Seg) : Bool :=
  decide ((((s.1.rank*379+s.2.rank)%997).toNat / 2^j)%2 = 1)

def arrange : ℕ → List Seg → List Seg
  | 0, L => L.insertionSort (fun x y => before x y = true)
  | j+1, L => arrange j (L.filter (bit j)) ++ arrange j (L.filter (fun x => !bit j x))

def sorted (o : Bool) (L : List Seg) := arrange 5 (L.map (normal o))
def cancel (o : Bool) (L : List Seg) :=
  let A := L.flatMap splitEdge
  decide (sorted o A = sorted o (A.map Prod.swap))

end RegularDissection.Whole
