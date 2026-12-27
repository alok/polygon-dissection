import RegularDissection.RadialLists
import Mathlib.Data.List.Sort

/-! At layer h add the number of horizontal wraps to the first integer
coordinate. The third direction then has increment (2,-1,1) on every
pair of consecutive layers. For the hexagon the increment is (1,-1,0). -/
namespace RegularDissection.Stars
open Radial

abbrev Site := ℕ × ℕ × ℕ
abbrev Tag := ℕ × Bool × Bool

def level (l : Tag) : List Site :=
  (board (if l.2.2 then 16 else 15)).map fun p =>
    (p.1 + l.2.1.toNat,p.2,l.1)

def target (L : List Tag) := L.flatMap level

def forward (layers : Bool) (x y : Site) (k : Fin 3) : Bool :=
  if k = 0 then decide (y = (x.1+1,x.2.1,x.2.2))
  else if k = 1 then decide (y = (x.1,x.2.1+1,x.2.2))
  else decide (y.1 = x.1 + (1+layers.toNat) ∧ y.2.1+1 = x.2.1 ∧ y.2.2 = x.2.2+layers.toNat)

def edge (b : Bool) (x y : Site) (k : Fin 3) := forward b x y k || forward b y x k

structure Star where
  center : Site
  p : Site
  q : Site
  u : Site
  i : Fin 3
  j : Fin 3
  k : Fin 3

def Star.sites (s : Star) := [s.p,s.q,s.u,s.center]
def Star.good (b : Bool) (s : Star) :=
  edge b s.p s.center s.i && edge b s.q s.center s.j && edge b s.u s.center s.k &&
    decide (s.i ≠ s.j ∨ s.j ≠ s.k)

def rank (x : Site) := x.1 + 20*x.2.1 + 400*x.2.2
def bitAt (j : ℕ) (x : Site) := decide ((rank x / 2^j)%2 = 1)
def arrange : ℕ → List Site → List Site
  | 0,L => L.insertionSort (fun a b => rank a ≤ rank b)
  | j+1,L => arrange j (L.filter (bitAt j)) ++ arrange j (L.filter (fun x => !bitAt j x))

def test (b : Bool) (L : List Tag) (T : List Star) :=
  T.all (Star.good b) && decide (arrange 5 (T.flatMap Star.sites) = arrange 5 (target L))
def certified (b : Bool) (L : List Tag) := ∃ T, test b L T = true

def single (a : Bool) : List Tag := [(0,false,a)]
def pair (a e b : Bool) : List Tag := [(0,false,a),(1,e,b)]
def triple (a e b f c : Bool) : List Tag := [(0,false,a),(1,e,b),(2,f,c)]

def legal (a e b : Bool) : Prop := if e then (b = true → a = true) else (a = true → b = true)

def ShortTables :=
  (∀ a e b, legal a e b → certified true (pair a e b)) ∧
  (∀ a e b f c, legal a e b → (e = true → f = true) → legal b (f && !e) c →
    certified true (triple a e b f c))

/- The compact input supplies a centre and three signed directions.
The test independently verifies the resulting increments and coverage. -/
def neighbor (b : Bool) (x : Site) (k : ℕ) : Site :=
  match k with
  | 0 => (x.1+1,x.2.1,x.2.2)
  | 1 => (x.1,x.2.1+1,x.2.2)
  | 2 => (x.1+(1+b.toNat),x.2.1-1,x.2.2+b.toNat)
  | 3 => (x.1-1,x.2.1,x.2.2)
  | 4 => (x.1,x.2.1-1,x.2.2)
  | _ => (x.1-(1+b.toNat),x.2.1+1,x.2.2-b.toNat)

def decode (b : Bool) (n : ℕ) : Star :=
  let h := n/216
  let x : Site := ((h/16)%17,h%16,h/(16*17))
  let i := (n/36)%6
  let j := (n/6)%6
  let k := n%6
  ⟨x,neighbor b x i,neighbor b x j,neighbor b x k,⟨i%3,by omega⟩,⟨j%3,by omega⟩,⟨k%3,by omega⟩⟩

end RegularDissection.Stars
