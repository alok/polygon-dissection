import RegularDissection.FrameRLine
open Finset
open scoped Classical
namespace RegularDissection.Frame

variable {ι : Type*} {S : Finset ι}
    {x v : ι → ℝ} {X d L W a b s : ℝ}

/-- Above each point except the top one, use only the first d units
    before a higher point in the same column. -/
def below (S : Finset ι) (x v : ι → ℝ) (i : ι) : Prop :=
  ∃ j ∈ S, x i=x j ∧ v i<v j

theorem strip_counts
    (hX : 0<X) (hd : 0<d) (hL : 0≤L) (hW : 0≤W)
    (hx : ∀ i ∈ S, ∀ j ∈ S, x i ≠ x j → X ≤ |x i-x j|)
    (hv : ∀ i ∈ S, ∀ j ∈ S, x i=x j → i≠j → d ≤ |v i-v j|)
    (hy : ∀ i ∈ S, a ≤ v i ∧ v i ≤ a+L)
    (hw : ∀ i ∈ S, b ≤ x i+s*v i ∧ x i+s*v i ≤ b+W) :
    (S.card:ℝ)*d*X ≤ L*(W+X) + d*(W+|s| *L+X) := by
  let P := below S x v
  let G := S.filter P
  let T := S.filter fun i => ¬P i
  have hg (i) (hi : i ∈ G) :
      i ∈ S ∧ v i+d ≤ a+L ∧
      ∀ t : ℝ, v i ≤ t → t < v i+d → b ≤ x i+s*t ∧ x i+s*t ≤ b+W := by
    obtain ⟨hi',j,hj,he,hlt⟩ := mem_filter.mp hi
    have h := hv j hj i hi' he.symm (by intro h; subst j; exact lt_irrefl _ hlt)
    rw [abs_of_pos (sub_pos.mpr hlt)] at h
    have hiw := hw i hi'
    have hjw := hw j hj
    rw [← he] at hjw
    refine ⟨hi',by linarith [(hy j hj).2],?_⟩
    intro t ht ht'
    rcases le_total 0 s with h'|h'
    · constructor <;> linarith [mul_le_mul_of_nonneg_left ht h',
        mul_le_mul_of_nonneg_left (show t≤v j by linarith) h']
    · constructor <;> linarith [mul_le_mul_of_nonpos_left ht h',
        mul_le_mul_of_nonpos_left (show t≤v j by linarith) h']
  have hc (t : ℝ) : ((G.filter fun i => v i≤t ∧ t<v i+d).card:ℝ)*X ≤ W+X := by
    apply line x hX hW
    · intro i hi j hj hij
      obtain ⟨hi',hit,hit'⟩ := mem_filter.mp hi
      obtain ⟨hj',hjt,hjt'⟩ := mem_filter.mp hj
      have hi₀ := (hg i hi').1
      have hj₀ := (hg j hj').1
      apply hx i hi₀ j hj₀
      intro he
      have h := hv i hi₀ j hj₀ he hij
      exact (not_lt_of_ge h) (abs_lt.mpr ⟨by linarith,by linarith⟩)
    · intro i hi j hj
      obtain ⟨hi',hit,hit'⟩ := mem_filter.mp hi
      obtain ⟨hj',hjt,hjt'⟩ := mem_filter.mp hj
      linarith [(hg i hi').2.2 t hit hit',(hg j hj').2.2 t hjt hjt']
  have hG := sweep v hX (by positivity : 0≤W+X) hd.le (le_add_of_nonneg_right hL : a≤a+L)
    (s:=G) (fun i hi => hy i (hg i hi).1) hc
  have hlen : (∑ i ∈ G, (min (a+L) (v i+d)-v i)) = (G.card:ℝ)*d := by
    calc
      _ = ∑ _i ∈ G, d := sum_congr rfl fun i hi => by
        rw [min_eq_right (hg i hi).2.1]; ring
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [hlen] at hG
  have hT : (T.card:ℝ)*X ≤ W+|s| *L+X := by
    apply line x hX (by positivity)
    · intro i hi j hj hij
      obtain ⟨hi',hni⟩ := mem_filter.mp hi
      obtain ⟨hj',hnj⟩ := mem_filter.mp hj
      apply hx i hi' j hj'
      intro he
      rcases lt_trichotomy (v i) (v j) with h|h|h
      · exact hni ⟨j,hj',he,h⟩
      · have ht := hv i hi' j hj' he hij
        rw [h,sub_self,abs_zero] at ht
        exact (not_le_of_gt hd) ht
      · exact hnj ⟨i,hi',he.symm,h⟩
    · intro i hi j hj
      have hi' := (mem_filter.mp hi).1
      have hj' := (mem_filter.mp hj).1
      have h : |v j-v i| ≤ L := abs_le.mpr
        ⟨by linarith [hy i hi',hy j hj'],by linarith [hy i hi',hy j hj']⟩
      have hb := le_trans (le_abs_self (s*(v j-v i))) (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h (abs_nonneg s) : |s*(v j-v i)| ≤ |s| *L)
      linarith [hw i hi',hw j hj']
  have hpart : G.card+T.card=S.card := card_filter_add_card_filter_not P
  have he : (G.card:ℝ)+T.card=S.card := by exact_mod_cast hpart
  rw [← he]
  linarith [mul_le_mul_of_nonneg_left hT hd.le]

end RegularDissection.Frame
