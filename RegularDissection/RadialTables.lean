import RegularDissection.RadialRoute

/-! The two short input tables are from freeforms/RESULT.md. The Lean
kernel checks all steps and the complete arrays of 190 and 210 positions. -/
namespace RegularDissection.Radial

def path (w x y z t : Point) : Walk :=
  if w.2 = x.2 then ⟨w,x,y,z,t⟩ else ⟨t,z,y,x,w⟩

def block : List Walk := [
  path (8,0) (7,0) (7,1) (6,1) (6,2),
  path (4,4) (4,3) (5,3) (5,2) (4,2),
  path (6,0) (5,0) (5,1) (4,1) (4,0),
  path (0,8) (0,7) (1,7) (1,6) (0,6),
  path (2,6) (2,5) (3,5) (3,4) (2,4),
  path (0,5) (1,5) (1,4) (0,4) (0,3),
  path (0,2) (0,1) (1,1) (1,0) (0,0),
  path (3,3) (2,3) (2,2) (1,2) (1,3),
  path (3,2) (3,1) (2,1) (2,0) (3,0)]

def cap : List Walk := [
  path (5,5) (5,6) (6,6) (6,7) (5,7),
  path (5,10) (5,9) (6,9) (6,8) (5,8),
  path (6,10) (7,10) (7,9) (8,9) (8,8),
  path (8,10) (9,10) (9,9) (10,9) (10,8),
  path (7,8) (7,7) (8,7) (8,6) (7,6),
  path (9,8) (9,7) (10,7) (10,6) (9,6)]

def move (f : Point → Point) (s : List Walk) :=
  s.map fun r => path (f r.w) (f r.x) (f r.y) (f r.z) (f r.t)

def offset (i j : ℕ) := move (fun z => (z.1+i,z.2+j))

def rectangle (w h : ℕ) : List Walk :=
  (List.range w).flatMap fun i => (List.range h).flatMap fun j =>
    offset (2*i) (5*j) [path (0,2) (0,1) (1,1) (1,0) (0,0),
      path (1,2) (1,3) (0,3) (0,4) (1,4)]

def turnTable := move (fun z => (10-z.2,z.1))
def sides (m : ℕ) := offset m 0 block ++ offset 0 m block

def small := sides 10 ++ rectangle 5 2
def large :=
  let t := turnTable (offset 5 6 (rectangle 3 1))
  sides 11 ++ cap ++ t ++ turnTable t ++ turnTable (turnTable t)

set_option maxRecDepth 8192 in
theorem small_checked : covers small 19 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem large_checked : covers large 20 = true := by decide +kernel

end RegularDissection.Radial
