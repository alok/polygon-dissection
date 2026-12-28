import RegularDissection.ArcStep28

noncomputable section
namespace RegularDissection.Frame.Inward

variable {X Y : ℝ} {t : ℝ × ℝ} (z : ℤ × ℤ)

def up (X : ℝ) (ht : |t.2| ≤ Y) : Walk28 Y 0 where
  t := t
  m k := (walk X Y t z k).1
  n k := (walk X Y t z k).2
  len := steps z
  inside := by simpa using ht
  step k h := (walk_step X Y t z k h).1

def across (Y : ℝ) (ht : |t.1| ≤ X) : Walk28 X 0 where
  t := (t.2,t.1)
  m k := (walk X Y t z k).1
  n k := -(walk X Y t z k).2
  len := steps z
  inside := by simpa using ht
  step k h := by
    simpa only [pos, Int.cast_neg,sub_neg_eq_add] using (walk_step X Y t z k h).2

theorem swap (ht : |t.1| ≤ X) (Y : ℝ) (k : ℕ) :
    ((across z Y ht).pt Y k).2 = (pos X Y t (walk X Y t z k)).1 := by
  simp only [Walk28.pt,across,pos,Int.cast_neg,sub_neg_eq_add]

theorem stay {C : ℝ} (P : Walk28 Y 0) (hy : 0 < Y) (h : Y ≤ C)
    (h0 : |(P.pt X 0).2| ≤ C) {k : ℕ} (hk : k ≤ P.len) :
    |(P.pt X k).2| ≤ C := by
  obtain ⟨a,b⟩ := P.hull (A:=X) hy hk
  exact abs_le.mpr ⟨le_trans (le_min (abs_le.mp h0).1 (by linarith)) a,
    le_trans b (max_le (abs_le.mp h0).2 (by linarith))⟩

/-- Either coordinate clears the outermost strip on the first move. -/
theorem after {C : ℝ} (P : Walk28 Y 0) (hy : 0 < Y) (h : Y ≤ C)
    (h0 : |(P.pt X 0).2| ≤ C) {k : ℕ} (hk : k < P.len) :
    |(P.pt X (k+1)).2| ≤ max Y (C-Y) := by
  obtain ⟨lo,hi⟩ := abs_le.mp (stay P hy h h0 hk.le)
  have b₁ := le_max_left Y (C-Y)
  have b₂ := le_max_right Y (C-Y)
  rcases P.vertical (A:=X) hy hk with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    apply abs_le.mpr <;> constructor <;> linarith

theorem both {C D : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hX : X ≤ C) (hY : Y ≤ D) (ht : |t.1| ≤ X) (hu : |t.2| ≤ Y)
    (hi : |(pos X Y t z).1| ≤ C) (hj : |(pos X Y t z).2| ≤ D)
    {k : ℕ} (hk : k ≤ steps z) :
    |(pos X Y t (walk X Y t z k)).1| ≤ C ∧
    |(pos X Y t (walk X Y t z k)).2| ≤ D := by
  rw [← swap z ht Y k]
  refine ⟨stay (across z Y ht) hx hX ?_ hk,stay (up z X hu) (X:=X) hy hY ?_ hk⟩
  · rwa [swap,walk]
  · change |(pos X Y t (walk X Y t z 0)).2| ≤ D
    rwa [walk]

end RegularDissection.Frame.Inward
