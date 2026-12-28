import RegularDissection.OscUnit28
import RegularDissection.TinyPair28
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

/-- Round the midpoint of a whole block. This also handles an even
    number of points, when the midpoint itself is not a grid direction. -/
theorem block_arc {N : ℕ} (fit : ((N:ℝ)+1)*‖G.z‖*(G.p*G.t) ≤ 5*G.s)
    (i : ℤ) {x : ℂ} (hx : ‖x‖ ≤ 2*‖G.z‖) :
    ∃ k : ℤ, ∀ l : ℕ, l ≤ N →
      |‖x+ray G.z G.t (i+G.p*(k+l))‖-G.C| ≤ 3*G.s := by
  obtain ⟨A,W,hA,hW,rfl⟩ := paired (G.hs.trans_le G.len) hx
  let h := (G.p:ℝ)*G.t
  let Z := ray G.z G.t i
  have nz : ‖Z‖ = ‖G.z‖ := by
    rw [show Z=G.z*dir G.t i from rfl,norm_mul,show ‖dir G.t i‖=1 from unit _,mul_one]
  obtain ⟨k,hk⟩ := Direct.round (Z*turn (N/2*h)) W
    (by rw [norm_mul,nz,unit,mul_one,hW]) (show 0<h from G.mesh.1)
  rw [norm_mul,nz,unit,mul_one,mul_assoc,dir,← Direct.add] at hk
  refine ⟨k,?_⟩
  intro l hl
  have e : ray G.z G.t (i+G.p*(k+l))=Z*turn (((k:ℝ)+l)*h) := by
    unfold ray
    rw [translate,← mul_assoc]
    change Z*turn (((k+(l:ℤ):ℤ):ℝ)*h) = _
    rw [Int.cast_add,Int.cast_natCast]
  have width : |((k:ℝ)+l)*h-(N/2*h+k*h)| ≤ N/2*h := by
    have le : (l:ℝ) ≤ N := by exact_mod_cast hl
    have hh : 0 < h := G.mesh.1
    apply abs_le.mpr
    constructor <;> linarith only [mul_le_mul_of_nonneg_right le hh.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) hh.le]
  let D := Z*turn (((k:ℝ)+l)*h)
  have close : ‖D-Z*turn (N/2*h+k*h)‖ ≤ ‖G.z‖*(N/2*h) := by
    unfold D
    rw [← mul_sub,norm_mul,nz]
    exact mul_le_mul_of_nonneg_left ((Direct.dist _ _).trans width) (norm_nonneg _)
  have est : ‖A-W+D-A‖ ≤ 5*G.s/2 := by
    rw [show A-W+D-A=D-W by ring]
    change ((N:ℝ)+1)*‖G.z‖*h ≤ 5*G.s at fit
    have tri := dist_triangle D (Z*turn (N/2*h+k*h)) W
    simp only [dist_eq_norm] at tri
    linarith only [fit,close,hk,tri]
  rw [e]
  have near := abs_le.mp (abs_norm_sub_norm_le (A-W+D) A)
  change |‖A-W+D‖-G.C| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [near.1,near.2,hA,est,(abs_le.mp G.centre).1,
    (abs_le.mp G.centre).2]

end RegularDissection.Frame.Direct.Diagram
