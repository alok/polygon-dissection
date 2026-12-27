import RegularDissection.WideDirections

/-! Three cyclic transitions between a short and a long barycentric
coordinate. Only three affine lines have to be excluded. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Bands
variable {n : ℕ} {A : Plane} {F : Chart} {d : ℝ}

def triangle (M : ℝ) := {z : XY | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 < M}

theorem cut_bits (h p q : ℝ) (hd : 0 < d) (hp : p ≠ h)
    (hs : p+q ≠ 2*h) (ht : p+q ≠ 3*h) :
    bit ((p,q-h) ∈ trapezium 1 h) +
      bit ((q,p) ∈ trapezium 1 h) +
      bit ((3*h-(p+q),d*q) ∈ trapezium d h) = bit ((p,q) ∈ triangle (3*h)) := by
  have he : d*(3*h-(p+q)) + d*q < 2*d*h ↔ 3*h-(p+q)+q < 2*h := by
    rw [← mul_add,show 2*d*h = d*(2*h) by ring,mul_lt_mul_iff_right₀ hd]
  simp only [trapezium,wedge,zone,triangle,mem_ofPred_eq,mul_one,one_mul,
    mul_nonneg_iff_of_pos_left hd,he]
  unfold bit
  split_ifs <;> grind

theorem Chart.avoid_east (he : east ∈ F.allowed n A) (c : ℝ) :
    ∀ᶠ z in residual Plane, (F z).1 ≠ c := by
  obtain ⟨u,_,hu⟩ := he
  have hs := congrArg Prod.fst hu
  simp only [Chart.step,Prod.fst_sub,east] at hs
  exact F.first.avoid ⟨u,0,by linarith⟩ c

theorem Chart.avoid_sum (he : east ∈ F.allowed n A) (c : ℝ) :
    ∀ᶠ z in residual Plane, (F z).1+(F z).2 ≠ c := by
  obtain ⟨u,_,hu⟩ := he
  have hs := congrArg Prod.fst hu
  have ht := congrArg Prod.snd hu
  simp only [Chart.step,Prod.fst_sub,Prod.snd_sub,east] at hs ht
  refine (F.first.add F.second).avoid ⟨u,0,?_⟩ c
  linarith

theorem triangle_cut (he : east ∈ F.allowed n A) (hd : 0 < d) (h : ℝ) :
    (F.move 0 h).piece (trapezium 1 h) + F.flip.piece (trapezium 1 h) +
      ((F.third d).move (-(3*h)) 0).piece (trapezium d h) =ᶠ[residual Plane]
      F.piece (triangle (3*h)) := by
  filter_upwards [Chart.avoid_east he h,Chart.avoid_sum he (2*h),Chart.avoid_sum he (3*h)]
    with z hp hs ht
  have hx : 0-((F z).1+(F z).2)- -(3*h) = 3*h-((F z).1+(F z).2) := by ring
  change bit (((F z).1-0,(F z).2-h) ∈ trapezium 1 h) +
    bit (((F z).2,(F z).1) ∈ trapezium 1 h) +
    bit ((0-((F z).1+(F z).2)- -(3*h),d*(F z).2-0) ∈ trapezium d h) =
    bit (F z ∈ triangle (3*h))
  rw [sub_zero,hx,sub_zero]
  exact cut_bits h _ _ hd hp hs ht

end RegularDissection.Bands
