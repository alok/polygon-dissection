import RegularDissection.Columns
import RegularDissection.Inclination

/-! Realization of both residue classes by the actual two lists of moves. -/
noncomputable section
open Pentagon
open OddFour (vertex)
namespace RegularDissection.Blocks.Phase
variable {a b : ℕ} [NeZero a] [NeZero b] (p : Phase a b)

def point : Plane := vertex (a*b) (low a p.l)

def angle (j : Fin b) (t : Bool) := if t then p.second j else p.first j

def action (j : Fin b) (i : Index a) := spin (-low a j) (vector a b p.point i)

omit [NeZero b] in
theorem low_val (j : Fin b) : (low a j).val = j.val := by
  change j.val+b*0 = _
  simp

omit [NeZero b] in
theorem point_ray : p.point = ray (a*b) (2*p.l.val) := by
  rw [point,← ray.vertex_eq,low_val]

theorem action_ray (j : Fin b) (i : Fin a) (t : Bool) :
    p.action j (i,t) = Wedge.normal (a*b) (p.angle j t + 2*b*i.val) := by
  have hh : (high b i).val = b*i.val := by change 0+b*i.val = _; omega
  have hn : 1 < a*b := by
    have : 3 ≤ a*b := p.layers.trans (Nat.le_mul_of_pos_left b (by have := p.rows; omega))
    omega
  have h₁ : (1 : Fin (a*b)).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt hn]
  cases t
  · change spin (-low a j) (spin (high b i) p.point) =
      Wedge.normal (a*b) (p.first j + 2*b*i.val)
    rw [point_ray,ray.rotate,ray.unrotate,hh,low_val,Wedge.normal,first]
    congr 1; push_cast; ring
  change spin (-low a j) (spin (high b i) (reverse (a*b) p.point)) =
    Wedge.normal (a*b) (p.second j + 2*b*i.val)
  rw [reverse,point_ray,ray.flip,ray.unrotate,h₁,← ray.minus,ray.rotate,ray.unrotate,
    hh,low_val,Wedge.normal,second]
  congr 1; push_cast; ring

omit [NeZero b] in
theorem realize {t d : ℤ} (h : d ≡ t [ZMOD 2*b]) :
    ∃ i : Fin a, d ≡ t + 2*b*i.val [ZMOD 2*(↑(a*b):ℤ)] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp h.symm
  have ha : 0 < (a:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  have hn := Int.emod_nonneg k ha.ne'
  have hs := Int.emod_lt_of_pos k ha
  let i : Fin a := ⟨(k%a).toNat,by omega⟩
  have hi : (i.val:ℤ) = k%a := Int.toNat_of_nonneg hn
  obtain ⟨z,hz⟩ := Int.modEq_iff_add_fac.mp (Int.mod_modEq k a).symm
  refine ⟨i,Int.modEq_iff_add_fac.mpr ⟨z,?_⟩⟩
  rw [hi,hz,hk]
  push_cast; ring

variable {p} {j : Fin b} {d : ℤ}

theorem Allowed.move (h : p.Allowed j d) :
    ∃ i : Index a, p.action j i = Wedge.normal (a*b) d := by
  have he : ∃ t, d ≡ p.angle j t [ZMOD 2*b] := by
    rcases h with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨t,ht⟩ := he
  obtain ⟨i,hi⟩ := realize (a := a) ht
  refine ⟨(i,t),?_⟩
  rw [action_ray,Wedge.normal,Wedge.normal]
  exact ray.congr ((hi.symm.add_right 1).add_right _)

end RegularDissection.Blocks.Phase
