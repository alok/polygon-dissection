import RegularDissection.Basic
import Mathlib.Data.List.Sort

/-! A finite test on Laurent coefficients. Sorting is only a permutation,
and full integer vectors, not their ranks, have to agree at the end. -/
namespace RegularDissection.Seven

structure Seed where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq

structure V where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  deriving DecidableEq

abbrev Seg := V × V
abbrev Tr := Seed × Seed × Seed

def V.add (p q : V) : V :=
  ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e,p.f+q.f,p.g+q.g⟩
def V.neg (p : V) : V := ⟨-p.a,-p.b,-p.c,-p.d,-p.e,-p.f,-p.g⟩
def V.times (p : V) (k : ℤ) : V :=
  ⟨k*p.a,k*p.b,k*p.c,k*p.d,k*p.e,k*p.f,k*p.g⟩
def V.div (p : V) (k : ℕ) : V :=
  ⟨p.a/k,p.b/k,p.c/k,p.d/k,p.e/k,p.f/k,p.g/k⟩
def V.width (p : V) :=
  Nat.gcd p.a.natAbs (Nat.gcd p.b.natAbs (Nat.gcd p.c.natAbs (Nat.gcd p.d.natAbs
    (Nat.gcd p.e.natAbs (Nat.gcd p.f.natAbs p.g.natAbs)))))

def chain (x w : V) : ℕ → List Seg
  | 0 => []
  | n+1 => (x,x.add w) :: chain (x.add w) w n

def splitEdge (s : Seg) : List Seg :=
  let v := s.2.add s.1.neg
  let n := v.width
  let w := v.div n
  if 1 < n ∧ s.1.add (w.times n) = s.2 then chain s.1 w n else [s]

def V.low (p : V) := p.a = 0 ∧ p.b = 0 ∧ p.c = 0
instance (p : V) : Decidable p.low := by unfold V.low; infer_instance
def V.down (p : V) : V := ⟨p.d,p.e,p.f,p.g,0,0,0⟩
def V.rank (p : V) : ℤ :=
  (((((p.a*32+p.b)*32+p.c)*32+p.d)*32+p.e)*32+p.f)*32+p.g

def lower (s : Seg) : Seg :=
  if s.1.low ∧ s.2.low then (s.1.down,s.2.down) else s

def orient (s : Seg) : Seg :=
  if s.1.rank < 0 ∨ (s.1.rank = 0 ∧ s.2.rank < 0) then (s.1.neg,s.2.neg) else s

def canon (s : Seg) := orient (lower (lower s))

def before (x y : Seg) : Bool :=
  decide (x.1.rank < y.1.rank ∨ (x.1.rank = y.1.rank ∧ x.2.rank ≤ y.2.rank))

def ordered (L : List Seg) := (L.map canon).insertionSort (fun x y => before x y = true)

def cancels (L : List Seg) :=
  let A := L.flatMap splitEdge
  decide (ordered A = ordered (A.map Prod.swap))

def base (p : Seed) : V := ⟨p.a,p.b,p.c,p.d,p.e,0,0⟩
def once (p : Seed) : V := ⟨0,p.a,p.b,p.c,p.d,p.e,0⟩
def twice (p : Seed) : V := ⟨0,0,p.a,p.b,p.c,p.d,p.e⟩
def plus (p : Seed) : V := ⟨p.a,p.b,p.c+2,p.d,p.e,0,0⟩
def flip (p : Seed) : V := ⟨0,p.e,p.d,p.c+2,p.b,p.a,0⟩

def triangle (f : Seed → V) (p : Tr) : List Seg :=
  [(f p.2.1,f p.2.2),(f p.2.2,f p.1),(f p.1,f p.2.1)]

def rims (k : ℤ) : List Seg :=
  [(⟨0,0,0,k,0,0,0⟩,⟨0,0,k,0,0,0,0⟩),
   (⟨0,0,0,0,k,0,0⟩,⟨0,0,0,k,0,0,0⟩),
   (⟨0,0,0,0,0,k,0⟩,⟨0,0,0,0,k,0,0⟩)]

def boundary (Q : List Tr) (k : ℤ) : List Seg :=
  Q.flatMap (triangle base) ++ Q.flatMap (triangle once) ++
  Q.flatMap (triangle twice) ++ Q.flatMap (triangle plus) ++
  (Q.flatMap (triangle flip)).map Prod.swap ++ rims k

end RegularDissection.Seven
