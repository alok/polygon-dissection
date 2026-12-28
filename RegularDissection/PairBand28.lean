import RegularDissection.PairPath28

open Finset
namespace RegularDissection.Frame
open Path28

variable {S D : ℝ} {A B δ : ℂ}

/-- A full endpoint and either of the adjacent half-steps. -/
def safe28 (D : ℝ) (z : ℂ) : Prop :=
  ‖z‖ < 0.634*D ∧ |z.im| < 0.147*D ∧
    ∀ p : ℂ, ‖p‖ ≤ 0.301*D → ‖z+p‖ < 0.935*D

def axis28 (S : ℝ) (A : ℂ) := ‖A‖ ≤ S ∧ |A.im| ≤ 0.22604*S

def short28 (S : ℝ) (δ : ℂ) :=
  ‖δ‖ ≤ 0.502214424*S ∧ |δ.im| ≤ (0.501*0.24159+0.001214424)*S

theorem im_scale28 {x : ℝ} {a : ℂ} : |((x:ℂ)*a).im| = |x| * |a.im| := by
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]

theorem safe_offset28 (hs : S < 0.422*D) (ha : axis28 S A) (hb : axis28 S B)
    (hδ : short28 S δ) {x y t : ℝ}
    (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) (ht : |t| ≤ 1) :
    safe28 D (((x:ℂ)*A+(y:ℂ)*B)+(t:ℂ)*δ) := by
  have hD : 0 < D := by linarith [ha.1, norm_nonneg A]
  have hu := two_axes ha.1 hb.1 hx hy
  have h₁ : ‖(t:ℂ)*δ‖ ≤ 0.502214424*S := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hδ.1
  have hm : ‖(x:ℂ)*A+(y:ℂ)*B+(t:ℂ)*δ‖ < 0.634*D :=
    lt_of_le_of_lt (norm_add_le _ _) (by linarith only [hu,h₁,hs,hD])
  refine ⟨hm,?_,fun p hp => lt_of_le_of_lt (norm_add_le _ _) (by linarith only [hm,hp])⟩
  rw [Complex.add_im,Complex.add_im]
  apply lt_of_le_of_lt (abs_add_le _ _)
  apply lt_of_le_of_lt (add_le_add_left (abs_add_le _ _) _)
  rw [im_scale28,im_scale28,im_scale28]
  linarith only [hs,hD,mul_le_mul hx ha.2 (abs_nonneg _) (by norm_num),
    mul_le_mul hy hb.2 (abs_nonneg _) (by norm_num),
    mul_le_mul ht hδ.2 (abs_nonneg _) (by norm_num)]

/-- This bounds actual fold vertices, not just the continuous segment.
    Orient each of the two axes so its required correction is nonnegative. -/
theorem fold_safe28 (hs : S < 0.422*D) (ha : axis28 S A) (hb : axis28 S B)
    (hδ : short28 S δ) {x y d e : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (he : δ = (d:ℂ)*A+(e:ℂ)*B) {i j : ℕ}
    (hi : |x+d-i| ≤ 1/2) (hj : |y+e-j| ≤ 1/2) :
    let z := (x:ℂ)*A+(y:ℂ)*B+δ
    follows (-A) (-B) (safe28 D) z (atStep z A B i j) (i+j) := by
  apply through hx hy _ _ _ _ _ _ i j rfl
  · exact ⟨1,zero_le_one,le_rfl,by simpa only [cell,one_mul] using hi,
      by simpa only [cell,one_mul] using hj⟩
  · intro m n hm
    obtain ⟨t,ht,ht',hi,hj⟩ := hm
    have eq : atStep ((x:ℂ)*A+(y:ℂ)*B+δ) A B m n =
        (((x+t*d-m:ℝ):ℂ)*A+((y+t*e-n:ℝ):ℂ)*B) + ((1-t:ℝ):ℂ)*δ := by
      unfold atStep
      rw [he]
      push_cast
      ring
    rw [eq]
    exact safe_offset28 hs ha hb hδ hi hj (by rw [abs_le]; constructor <;> linarith)

end RegularDissection.Frame
