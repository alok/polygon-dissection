import RegularDissection.CentralSquare28

noncomputable section
namespace RegularDissection.Frame.Central
open Direct
variable (G : Diagram) {m : ℕ}

theorem periodic (cycle : m*G.t = 2*Real.pi) (x : ℂ) (j k : ℤ) :
    G.rot (j+(m:ℤ)*k) x = G.rot j x := by
  have c : dir G.t ((m:ℤ)*k) = 1 := by
    rw [dir,turn,Int.cast_mul,Int.cast_natCast,mul_comm (m:ℝ),mul_assoc,cycle]
    push_cast
    simpa only [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I k
  have d : G.rot ((m:ℤ)*k) x=x := by rw [Diagram.rot,c,one_mul]
  rw [G.rot_shift,d]

theorem finite_sides (hm : 0 < m) (cycle : m*G.t = 2*Real.pi) (x : ℂ) :
    x ∈ body G ↔ ∀ j : Fin m,
      |(G.rot j.val x).re| ≤ G.s/2 ∧ |(G.rot j.val x).im| ≤ G.s/2 := by
  refine ⟨fun h j => h j.val,?_⟩
  intro h j
  have e := Int.emod_nonneg j (show (m:ℤ) ≠ 0 by omega)
  have u := Int.emod_lt_of_pos j (show (0:ℤ)<m by omega)
  let k : Fin m := ⟨(j%m).toNat,by omega⟩
  have b := h k
  have r := periodic G cycle x (j%m) (j/m)
  rw [Int.emod_add_mul_ediv] at r
  rw [r,← show (k.val:ℤ) = j%m by dsimp [k]; omega]
  exact b

end RegularDissection.Frame.Central
