import RegularDissection.StripWalk28
open Finset
open scoped Classical
namespace RegularDissection.Frame

/-- No parity table or slope bounds. If the columns are sparse enough,
each half of the strip contains at most one point per column. -/
theorem thin_grid {X Y : ℝ} {S : Finset (ℝ × ℝ)} {o : ℝ × ℝ}
    (hx : 0 < X) (hy : 0 < Y) (hX : X ≤ 0.413) (hY : Y ≤ 0.096)
    (grid : ∀ p ∈ S, coset28 X Y o p)
    (box : ∀ p ∈ S, |p.1| ≤ 1.001 ∧ |p.2| ≤ 0.160) :
    2*X*Y*S.card ≤ 1.1592 := by
  have width (i) (hi : i ∈ S) := abs_le.mp (box i hi).1
  have height (i) (hi : i ∈ S) := abs_le.mp (box i hi).2
  have sep (i) (hi : i ∈ S) (j) (hj : j ∈ S) :=
    spacing28 hx hy (grid i hi) (grid j hj)
  by_cases h : Y ≤ 0.080
  · have hb := strip_counts (S:=S) (x:=Prod.fst) (v:=Prod.snd)
      (a:= -0.160) (b:= -1.001) (L:=0.320) (W:=2.002) (s:=0)
      hx (show 0 < 2*Y by linarith) (by norm_num) (by norm_num)
      (fun i hi j hj => (sep i hi j hj).1)
      (fun i hi j hj => (sep i hi j hj).2)
      (fun i hi => ⟨(height i hi).1,by linarith [height i hi]⟩)
      (fun i hi => by rw [zero_mul,add_zero]; constructor <;> linarith [width i hi])
    rw [abs_zero,zero_mul,add_zero,← add_mul] at hb
    have a := mul_le_mul (show 0.320+2*Y ≤ 0.480 by linarith)
      (show 2.002+X ≤ 2.415 by linarith) (by positivity) (by norm_num)
    linarith only [hb,a]
  · have half (T : Finset (ℝ × ℝ)) (sub : T ⊆ S) (a : ℝ)
        (band : ∀ p ∈ T, a ≤ p.2 ∧ p.2 ≤ a+0.160) :
        (T.card:ℝ)*X ≤ 2.002+X := by
      apply line Prod.fst hx (by norm_num)
      · intro i hi j hj ne
        apply (sep i (sub hi) j (sub hj)).1
        intro he
        have ht := (sep i (sub hi) j (sub hj)).2 he ne
        exact (not_lt_of_ge ht) (abs_lt.mpr (by constructor <;> linarith [band i hi,band j hj]))
      · intro i hi j hj
        linarith [width i (sub hi),width j (sub hj)]
    let P := fun p : ℝ × ℝ => p.2 ≤ 0
    have low := half (S.filter P) (filter_subset _ _) (-0.160) (by
      intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      change i.2 ≤ 0 at hp
      exact ⟨(height i hi).1,by linarith⟩)
    have high := half (S.filter (fun p => ¬ P p)) (filter_subset _ _) 0 (by
      intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      change ¬ i.2 ≤ 0 at hp
      constructor <;> linarith [height i hi])
    have w : (S.card:ℝ)*X ≤ 4.83 := by
      rw [← card_filter_add_card_filter_not P,Nat.cast_add]
      linarith only [low,high,hX]
    have a := mul_le_mul w hY hy.le (by norm_num)
    linarith only [a]

end RegularDissection.Frame
