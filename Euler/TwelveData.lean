import Euler.TwelveBase

/-! Three parts A-I, J-R, S-X from the drawing. All entries have been
multiplied by 1 + r⁻¹. A stored vector (0,b,c,d,e) denotes
b r⁻¹ + c + d r + e r². The 12 auxiliary triples are separate. -/
namespace RegularDissection.Euler396.Twelve
open Seven

def pieces : List Tr :=
  let A : Seed := ⟨0,0,-12,0,0⟩
  let B : Seed := ⟨0,0,-8,-4,0⟩
  let C : Seed := ⟨0,-6,-2,0,-2⟩
  let D : Seed := ⟨0,-8,-4,4,-4⟩
  let E : Seed := ⟨0,-4,-4,0,0⟩
  let F : Seed := ⟨0,0,-8,0,4⟩
  let G : Seed := ⟨0,-4,-6,2,0⟩
  let H : Seed := ⟨0,-8,-4,0,4⟩
  let I : Seed := ⟨0,-12,0,0,0⟩
  let J : Seed := ⟨0,0,-6,-6,0⟩
  let K : Seed := ⟨0,0,-4,-8,0⟩
  let L : Seed := ⟨0,-2,0,-2,-6⟩
  let M : Seed := ⟨0,-4,4,-4,-8⟩
  let N : Seed := ⟨0,0,0,-4,-4⟩
  let O : Seed := ⟨0,4,0,-8,0⟩
  let P : Seed := ⟨0,0,-4,-2,-2⟩
  let Q : Seed := ⟨0,4,-8,-4,0⟩
  let R : Seed := ⟨0,0,-4,-4,0⟩
  let S : Seed := ⟨0,-4,-4,4,0⟩
  let T : Seed := ⟨0,-8,0,8,-4⟩
  let U : Seed := ⟨0,-6,-2,4,0⟩
  let V : Seed := ⟨0,-6,-4,6,2⟩
  let W : Seed := ⟨0,-4,-8,0,8⟩
  let X : Seed := ⟨0,-6,-6,0,6⟩
  [(I,A,B),(B,C,D),(I,B,D),(I,D,E),(E,F,G),(I,E,G),(I,G,H),
   (R,J,K),(L,M,N),(N,O,P),(L,N,P),(L,P,Q),(K,L,Q),(R,K,Q),
   (S,T,U),(X,S,U),(X,U,V),(X,V,W)]

def auxiliary : List Tr := [
  (⟨0,0,0,-12,0⟩,⟨0,0,-8,-4,0⟩,⟨0,0,-12,0,0⟩),
  (⟨0,0,0,-12,0⟩,⟨0,0,-6,-6,0⟩,⟨0,0,-8,-4,0⟩),
  (⟨0,0,0,-12,0⟩,⟨0,0,-4,-8,0⟩,⟨0,0,-6,-6,0⟩),
  (⟨0,-2,-6,2,2⟩,⟨0,-4,-6,2,0⟩,⟨0,0,-8,0,4⟩),
  (⟨0,-12,0,0,0⟩,⟨0,-4,-8,0,8⟩,⟨0,0,-12,0,12⟩),
  (⟨0,-12,0,0,0⟩,⟨0,-6,-6,0,6⟩,⟨0,-4,-8,0,8⟩),
  (⟨0,-12,0,0,0⟩,⟨0,-8,-4,0,4⟩,⟨0,-6,-6,0,6⟩),
  (⟨0,4,-8,-4,0⟩,⟨0,0,-4,-2,-2⟩,⟨0,-2,-2,0,-2⟩),
  (⟨0,4,0,-4,8⟩,⟨0,-6,-2,4,0⟩,⟨0,-8,0,8,-4⟩),
  (⟨0,4,0,-4,8⟩,⟨0,0,0,0,4⟩,⟨0,-6,-2,4,0⟩),
  (⟨0,4,0,-4,8⟩,⟨0,2,2,0,4⟩,⟨0,0,0,0,4⟩),
  (⟨0,-6,-4,6,2⟩,⟨0,-6,-2,4,0⟩,⟨0,-8,0,4,0⟩)]

def spun (i : ℕ) (t : Tr) : Tr :=
  (turns i t.1,turns i t.2.1,turns i t.2.2)

def lines := auxiliary ++ auxiliary.map (spun 4) ++ auxiliary.map (spun 8)

end RegularDissection.Euler396.Twelve
