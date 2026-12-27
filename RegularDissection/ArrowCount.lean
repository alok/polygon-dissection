import RegularDissection.Arrows

/-! Count the two ends in each chart before summing by symmetry. -/
noncomputable section
open Set Pentagon
open scoped Classical
namespace RegularDissection.Blocks.Arrows
variable {ι : Type} [Fintype ι] {b : ℕ}

def byLayer (f : ι → Fin b) (P : ι → Set Plane) (j : Fin b) : Weight :=
  ∑ i, if f i = j then mark (P i) else 0

theorem byLayer_mark {f : ι → Fin b} {P : ι → Set Plane}
    (h : ∀ i k x, f i = f k → x ∈ P i → x ∈ P k → i = k)
    (j : Fin b) (x : Plane) :
    byLayer f P j x = mark {y | ∃ i, f i = j ∧ y ∈ P i} x := by
  simp only [byLayer,Finset.sum_apply,mark_apply,mem_ofPred_eq]
  by_cases he : ∃ i, f i = j ∧ x ∈ P i
  · rw [ite_eq_left he]
    obtain ⟨i,rfl,hi⟩ := he
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hk
      by_cases ht : f k = f i
      · have hn : x ∉ P k := fun hp => hk (h k i x ht hp hi)
        simp [ht,hn]
      simp [ht]
    exact fun hn => (hn (Finset.mem_univ _)).elim
  rw [ite_eq_right he]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hj : f i = j
  · have hn : x ∉ P i := fun hp => he ⟨i,hj,hp⟩
    simp [hj,hn]
  simp [hj]

variable (A : Arrows b ι)

def Single : Prop :=
  ∀ i k x, A.start i = A.start k → x ∈ A.cell i → x ∈ A.cell k → i = k

def DisjointImages : Prop :=
  ∀ i k x, A.stop i = A.stop k → x ∈ A.send i '' A.cell i →
    x ∈ A.send k '' A.cell k → i = k

def tally (P : ι → Set Plane) (j : Fin b) : Weight :=
  byLayer A.start P j + byLayer A.stop (fun i => A.send i '' P i) j

variable {A}

theorem tally_eq {P : ι → Set Plane} {T U : Set Plane}
    (hs : A.Single) (ht : A.DisjointImages)
    (hp : ∀ i x, x ∈ P i ↔ x ∈ A.cell i ∧ x ∉ A.incoming P (A.start i))
    (hsub : ∀ i, A.cell i ⊆ T) (htar : ∀ i, A.send i '' A.cell i ⊆ T)
    (hcover : ∀ j x, x ∈ T → x ∉ U → ∃ i, A.start i = j ∧ x ∈ A.cell i)
    (j : Fin b) (x : Plane) (hx : x ∉ U) : A.tally P j x = mark T x := by
  have he (i) : P i ⊆ A.cell i := fun y hy => ((hp i y).mp hy).1
  have h₁ : ∀ i k y, A.start i = A.start k → y ∈ P i → y ∈ P k → i = k :=
    fun i k y h h₁ h₂ => hs i k y h (he i h₁) (he k h₂)
  have h₂ : ∀ i k y, A.stop i = A.stop k → y ∈ A.send i '' P i →
      y ∈ A.send k '' P k → i = k :=
    fun i k y h h₁ h₂ => ht i k y h (image_mono (he i) h₁) (image_mono (he k) h₂)
  rw [tally,Pi.add_apply,byLayer_mark h₁,byLayer_mark h₂]
  have hs' : (∃ i, A.start i = j ∧ x ∈ P i) ↔ x ∈ T ∧ x ∉ A.incoming P j := by
    constructor
    · rintro ⟨i,rfl,hi⟩
      exact ⟨hsub i (he i hi),((hp i x).mp hi).2⟩
    rintro ⟨h₃,h₄⟩
    obtain ⟨i,rfl,hi⟩ := hcover j x h₃ hx
    exact ⟨i,rfl,(hp _ _).mpr ⟨hi,h₄⟩⟩
  change _ + mark (A.incoming P j) x = _
  rw [mark_apply,mem_ofPred_eq,hs']
  by_cases hi : x ∈ A.incoming P j
  · have hx' : x ∈ T := by
      obtain ⟨i,_,hy⟩ := hi
      exact htar i (image_mono (he i) hy)
    simp [hi,hx']
  simp [hi]

end RegularDissection.Blocks.Arrows
