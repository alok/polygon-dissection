import RegularDissection.DirectReal28

noncomputable section
namespace RegularDissection.Frame.Direct

def ray (z : ℂ) (t : ℝ) (i : ℤ) := z*dir t i

def sameLayers (p q : ℕ) (i e f g l : ℤ) :=
  (↑p:ℤ) ∣ e-i ∧ (↑q:ℤ) ∣ f-e ∧ (↑p:ℤ) ∣ g-f ∧
  (↑q:ℤ) ∣ l-g ∧ (↑p:ℤ) ∣ l-i

/-- The four labels are selected once, independently of the starting
point x. The two incident targets are measured relative to the actual
destination, so the same estimates can be used for the reversed path. -/
theorem four {t T : ℝ} {p q : ℕ} (ht : 0 < t) (hp : 0 < p) (hq : 0 < q)
    (i : ℤ) {z u : ℂ} (hz : ‖z‖=T) (hT : 1 ≤ T) (hu : ‖u‖ ≤ 1.02) :
    ∃ e f g l : ℤ, sameLayers p q i e f g l ∧
      ∀ x : ℂ, let v := ray z t
               let m := x+v e-v f
               let y := m+v g-v l
               ‖y-(x+u)‖ ≤ T*(2*(p*t)+q*t) ∧
               |‖x+v e‖-T| ≤ ‖y‖+T*(p*t/2) ∧ |‖m+v g‖-T| ≤ ‖y‖ ∧
               ‖m-y‖ ≤ ‖u‖/1.92+T*(q*t/2) := by
  have hi : ‖z*dir t i‖=T := by rw [norm_mul,hz,show ‖dir t i‖=1 from unit _,mul_one]
  obtain ⟨j,r,s,w,b,c⟩ := choose (h:=p*t) (k:=q*t) hi hT hu (by positivity) (by positivity)
  let e := i+p*j
  let f := e+q*r
  let g := f+p*s
  let l := e+p*s
  refine ⟨e,f,g,l,⟨⟨j,by dsimp [e]; ring⟩,⟨r,by dsimp [f]; ring⟩,⟨s,by dsimp [g]; ring⟩,
    ⟨-r,by dsimp [g,l,f]; ring⟩,⟨j+s,by dsimp [l,e]; ring⟩⟩,?_⟩
  let A := z*dir t i*dir (p*t) j
  let V := dir (q*t) r
  let W := dir (p*t) s
  have a : ‖A‖=T := by unfold A; rw [norm_mul,hi,show ‖dir (p*t) j‖=1 from unit _,mul_one]
  have E : ray z t e = A := by unfold ray e A; rw [translate,mul_assoc]
  have F : ray z t f = A*V := by unfold ray f; rw [translate,← mul_assoc]; rw [← E]; rfl
  have G : ray z t g = A*V*W := by unfold ray g; rw [translate,← mul_assoc]; rw [← F]; rfl
  have L : ray z t l = A*W := by unfold ray l; rw [translate,← mul_assoc]; rw [← E]; rfl
  intro x
  dsimp only
  rw [E,F,G,L]
  obtain ⟨d,r₁,r₂,r₃⟩ := geometry (x:=x) a (V:=V) (W:=W) (unit _) (unit _) w
  refine ⟨?_,r₁,r₂,r₃.trans_le c⟩
  rw [d,add_sub_add_left_eq_sub]
  exact b

end RegularDissection.Frame.Direct
