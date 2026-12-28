import RegularDissection.GlideFormula
import RegularDissection.GlidePath

noncomputable section
open Function
namespace RegularDissection.Glide

def points (G : ℂ → ℂ) : ℕ → ℂ × ℂ
  | 0 => (1,0)
  | i+1 => (G (points G i).2,G (points G i).1)

theorem odd_points (G : ℂ → ℂ) (s : ℕ) :
    points G (2*s+1) = (G^[2*s+1] 0,G^[2*s+1] 1) := by
  induction s with
  | zero => rfl
  | succ i ih =>
    rw [show 2*(i+1)+1 = 2*i+1+1+1 by omega,points,points,ih]
    simp only [iterate_succ_apply']

def OnLine (a w z : ℂ) := ∃ t : ℝ, z = a + t*w

def Along (E : ℂ → ℂ → ℤ) (a w : ℂ) :=
  ∀ p q v, OnLine a w p → OnLine a w q → OnLine a w v →
    E p q + E q v = E p v

theorem points_line {r : ℂ} (hr : r * star r = 1) (u : ℝ) (i : ℕ) :
    OnLine 1 (1-r) (points (step r u) i).1 ∧
    OnLine 0 (1-r) (points (step r u) i).2 := by
  induction i with
  | zero => exact ⟨⟨0,by simp [points]⟩,⟨0,by simp [points]⟩⟩
  | succ i ih =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih
    rw [points]
    change OnLine _ _ (step r u _) ∧ OnLine _ _ (step r u _)
    rw [ha,hb,shift hr,shift hr]
    refine ⟨⟨u+b-1,?_⟩,⟨u+a,?_⟩⟩ <;> simp only [step,mirror,map_one,map_zero] <;>
      push_cast <;> ring

theorem end_points {r : ℂ} (hr : r * star r = 1) (s : ℕ) :
    points (step r (amount s)) (2*s+1) = (r,0) := by
  rw [odd_points,last_step hr]
  simp [turn,mirror]

end RegularDissection.Glide
