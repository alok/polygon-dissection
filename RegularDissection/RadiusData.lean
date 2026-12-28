import RegularDissection.PairTable

/-! Doubled coordinates in the basis r⁻², r⁻¹, 1, r, r².
The subscripts follow the order of the original contours. -/
namespace RegularDissection.Whole
open Seven

def two_1 : List Tr :=
  let z0 : Seed := ⟨0,0,0,0,0⟩
  let z1 : Seed := ⟨0,0,2,0,0⟩
  let z2 : Seed := ⟨0,0,0,2,0⟩
  [(z0,z1,z2)]

def two_2 : List Tr :=
  let z0 : Seed := ⟨0,0,-6,0,0⟩
  let z1 : Seed := ⟨0,0,-2,-4,0⟩
  let z2 : Seed := ⟨0,0,-2,-2,0⟩
  let z3 : Seed := ⟨0,0,-4,0,0⟩
  let z4 : Seed := ⟨0,-2,-2,0,0⟩
  let z5 : Seed := ⟨0,-2,-4,0,0⟩
  [(z0,z1,z2),(z0,z2,z3),(z0,z3,z4),(z0,z4,z5)]

def two : List Tr :=
  two_1 ++ two_2

def lower : List Tr :=
  [(⟨0,0,0,0,0⟩,⟨0,2,0,0,0⟩,⟨0,0,2,0,0⟩)]

def upper : List Tr :=
  [(⟨0,0,2,0,0⟩,⟨0,-2,4,0,0⟩,⟨0,0,0,2,0⟩)]

def outer : List Tr :=
  let z0 : Seed := ⟨0,0,-6,0,0⟩
  let z1 : Seed := ⟨0,0,0,-6,0⟩
  let z2 : Seed := ⟨0,0,0,-4,0⟩
  let z3 : Seed := ⟨0,0,-2,-2,0⟩
  let z4 : Seed := ⟨0,2,-6,0,0⟩
  let z5 : Seed := ⟨0,0,-4,0,0⟩
  [(z2,z3,z4),(z1,z2,z4),(z0,z1,z4),(z0,z4,z5)]

def threeParts : List Tr := lower ++ upper ++ outer

/-- A, D, C, B are collinear, since (1+r²)/r is real.
The two auxiliary triples appear just once, outside the placements. -/
def straight : List Tr :=
  let a : Seed := ⟨0,0,0,0,-2⟩
  let b : Seed := ⟨0,0,0,-2,-2⟩
  let c : Seed := ⟨0,0,2,-6,0⟩
  let d : Seed := ⟨0,0,2,-4,0⟩
  [(a,d,c),(a,c,b)]

def template (o : Bool) := if o then two else threeParts
def extra (o : Bool) := if o then [] else straight

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem checked_radius (o : Bool) :
    cancel o (perimeter (template o) 6 ++ (extra o).flatMap (triangle base)) = true := by
  cases o <;> decide +kernel

end RegularDissection.Whole
