import RegularDissection.DirectInside28

noncomputable section
namespace RegularDissection.Frame.Direct

/-- A single code is evaluated at every reference angle. A shift adds
its integer to each edge label. Reversing a path uses the same edges. -/
inductive Script where
  | empty
  | quad (e f g l : ℤ)
  | back (P : Script)
  | thenDo (P Q : Script)
  | shift (d : ℤ) (P : Script)

def Script.size : Script → ℕ
  | .empty => 0
  | .quad _ _ _ _ => 1
  | .back P | .shift _ P => P.size
  | .thenDo P Q => P.size + Q.size

structure Diagram where
  p : ℕ
  q : ℕ
  t : ℝ
  s : ℝ
  C : ℝ
  z : ℂ
  S : ℤ → Set ℂ
  B : ℤ → Set ℂ
  hp : 0 < p
  hq : 0 < q
  ht : 0 < t
  hs : 0 < s
  len : s ≤ ‖z‖
  centre : |‖z‖-C| ≤ s/2
  period : ∀ i j, (p:ℤ) ∣ j-i → S j = S i
  disk : ∀ j y, ‖y‖ ≤ 2*s → y ∈ S j
  ring : ∀ j y, |‖y‖-C| ≤ 3*s → y ∈ B j

namespace Diagram
variable (G : Diagram)

def err := ‖G.z‖*(2*(G.p*G.t)+G.q*G.t)
def edge := Legal G.S G.B (ray G.z G.t)

/-- i is the required source layer. j is the current reference label. -/
def Runs (i : ℤ) : Script → ℤ → ℂ → ℂ → Prop
  | .empty, _, x, y => x = y
  | .quad e f g l,j,x,y =>
    sameLayers G.p G.q i (j+e) (j+f) (j+g) (j+l) ∧
      ∃ a m b, G.edge (j+e) x a ∧ G.edge (j+f) m a ∧
        G.edge (j+g) m b ∧ G.edge (j+l) y b
  | .back P,j,x,y => Runs i P j y x
  | .thenDo P Q,j,x,y => ∃ w, Runs i P j x w ∧ Runs i Q j w y
  | .shift d P,j,x,y => Runs i P (j+d) x y

def rot (j : ℤ) (v : ℂ) := dir G.t j * v

theorem rot_norm (j : ℤ) (v : ℂ) : ‖G.rot j v‖=‖v‖ := by
  rw [rot,norm_mul,show ‖dir G.t j‖=1 from unit _,one_mul]

theorem rot_add (j : ℤ) (u v : ℂ) : G.rot j (u+v)=G.rot j u+G.rot j v := mul_add _ _ _
theorem rot_sub (j : ℤ) (u v : ℂ) : G.rot j (u-v)=G.rot j u-G.rot j v := mul_sub _ _ _
theorem rot_shift (j d : ℤ) (u : ℂ) : G.rot (j+d) u=G.rot j (G.rot d u) := by
  unfold rot dir
  rw [Int.cast_add,add_mul,add,mul_assoc]

theorem rot_ray (j e : ℤ) : ray G.z G.t (j+e)=G.rot j (ray G.z G.t e) := by
  unfold rot ray dir
  rw [Int.cast_add,add_mul,add]
  ring

theorem layers {i j e f g l : ℤ} (o : sameLayers G.p G.q 0 e f g l)
    (j₀ : (G.p:ℤ) ∣ j-i) : sameLayers G.p G.q i (j+e) (j+f) (j+g) (j+l) := by
  obtain ⟨a,b,c,d,r⟩ := o
  rw [sub_zero] at a r
  unfold sameLayers
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,
    show j+e-i=(j-i)+e by ring,show j+l-i=(j-i)+l by ring]
  exact ⟨dvd_add j₀ a,b,c,d,dvd_add j₀ r⟩

end Diagram
end RegularDissection.Frame.Direct
