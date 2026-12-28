import RegularDissection.SevenTable

/-! The seven polygons at twice the coordinates in the drawing.
Entries correspond to powers -2, -1, 0, 1, 2 of the root. -/
namespace RegularDissection.Seven

def block1 : List Tr :=
  let z0 : Seed := ⟨0,0,-10,0,0⟩
  let z1 : Seed := ⟨0,0,-8,-2,0⟩
  let z2 : Seed := ⟨0,0,-6,-2,0⟩
  let z3 : Seed := ⟨0,0,-8,0,0⟩
  let z4 : Seed := ⟨0,-6,-2,0,0⟩
  let z5 : Seed := ⟨0,-8,-2,0,0⟩
  [(z0,z1,z2),(z0,z2,z3),(z0,z3,z4),(z0,z4,z5)]

def block2 : List Tr :=
  let z0 : Seed := ⟨0,0,-6,0,0⟩
  let z1 : Seed := ⟨0,0,-4,-2,0⟩
  let z2 : Seed := ⟨0,0,-3,-1,0⟩
  let z3 : Seed := ⟨0,0,-5,1,0⟩
  [(z0,z1,z2),(z0,z2,z3)]

def block3 : List Tr :=
  let z0 : Seed := ⟨0,-2,-4,0,0⟩
  let z1 : Seed := ⟨0,-1,-3,0,0⟩
  let z2 : Seed := ⟨0,-2,-2,0,0⟩
  let z3 : Seed := ⟨1,-3,-2,0,0⟩
  let z4 : Seed := ⟨0,-4,-2,0,0⟩
  [(z0,z1,z3),(z1,z2,z3),(z0,z3,z4)]

def block4 : List Tr :=
  let z0 : Seed := ⟨0,-2,-2,0,0⟩
  let z1 : Seed := ⟨0,-3,-1,0,0⟩
  let z2 : Seed := ⟨0,-4,-2,0,0⟩
  [(z0,z1,z2)]

def block5 : List Tr :=
  let z0 : Seed := ⟨0,0,0,5,-1⟩
  let z1 : Seed := ⟨0,0,0,4,0⟩
  let z2 : Seed := ⟨0,0,1,3,0⟩
  let z3 : Seed := ⟨0,0,2,4,0⟩
  let z4 : Seed := ⟨0,0,0,6,0⟩
  [(z0,z1,z2),(z0,z2,z3),(z0,z3,z4)]

def block6 : List Tr :=
  let z0 : Seed := ⟨0,1,-1,0,0⟩
  let z1 : Seed := ⟨0,2,0,0,0⟩
  let z2 : Seed := ⟨0,0,2,0,0⟩
  let z3 : Seed := ⟨0,0,1,-1,0⟩
  let z4 : Seed := ⟨0,0,0,0,0⟩
  [(z0,z1,z3),(z1,z2,z3),(z0,z3,z4)]

def block7 : List Tr :=
  let z0 : Seed := ⟨0,0,4,2,0⟩
  let z1 : Seed := ⟨0,-1,3,2,0⟩
  let z2 : Seed := ⟨0,0,2,2,0⟩
  [(z0,z1,z2)]

def seven : List Tr := block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem checked : cancels (boundary seven 10) = true := by decide +kernel

end RegularDissection.Seven
