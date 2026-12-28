import RegularDissection.SevenTable

namespace RegularDissection.Whole
open Seven

structure Placement where
  code : Seed → V
  turn : ℕ
  mirrored : Bool
  shift : ℕ

def edges (m : Placement) (Q : List Tr) : List Seg :=
  let L := Q.flatMap (triangle m.code)
  if m.mirrored then L.map Prod.swap else L

def table (M : List Placement) (Q : List Tr) := M.flatMap (fun m => edges m Q)

end RegularDissection.Whole
