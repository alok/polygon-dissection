import RegularPolygon.Positive

open OddFour (polygon)
open RegularPolygon

example (n k : ℕ) : CanDivide (polygon n) k ↔ RegularDissection.CanDissect n k := Iff.rfl

example : CanDivide (polygon 18) 30 :=
  thirds_to_three (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => ⟨9,rfl⟩)
example : CanDivide (polygon 30) 80 :=
  sixths_of_eight (by decide) ⟨15,rfl⟩ (by decide) (by decide) (by decide)
example : CanDivide (polygon 4) 29 := square_all (by decide)
example : CanDivide (polygon 6) 25 :=
  hex_known (by decide) (Or.inr (Or.inr (Or.inr (Or.inr ⟨5,by decide,by decide⟩))))

#check RegularDissection.divides_four_sides
#print axioms RegularDissection.divides_four_sides
#check RegularDissection.sides_divide_twice
#print axioms RegularDissection.sides_divide_twice
#check RegularDissection.six_ten
#print axioms RegularDissection.six_ten
#check RegularDissection.six_sixteen
#print axioms RegularDissection.six_sixteen
#check RegularDissection.square_all
#print axioms RegularDissection.square_all
#check RegularDissection.hex_square_factor
#print axioms RegularDissection.hex_square_factor
#check RegularDissection.hex_known
#print axioms RegularDissection.hex_known
#check RegularPolygon.CanDivide.similarity
#print axioms RegularPolygon.CanDivide.similarity
#check RegularPolygon.canDivide_iff_canDissect
#print axioms RegularPolygon.canDivide_iff_canDissect
#check RegularPolygon.divides_four_sides
#print axioms RegularPolygon.divides_four_sides
#check RegularPolygon.sides_divide_twice
#print axioms RegularPolygon.sides_divide_twice
#check RegularPolygon.six_ten
#print axioms RegularPolygon.six_ten
#check RegularPolygon.six_sixteen
#print axioms RegularPolygon.six_sixteen
#check RegularPolygon.square_all
#print axioms RegularPolygon.square_all
#check RegularPolygon.hex_known
#print axioms RegularPolygon.hex_known
#check RegularPolygon.thirds_to_three
#print axioms RegularPolygon.thirds_to_three
#check RegularPolygon.sixths_of_eight
#print axioms RegularPolygon.sixths_of_eight
