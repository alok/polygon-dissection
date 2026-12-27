import RegularDissection.BandTrack

/-! Restrict a patch until its bar fits in integer squares and no two
of its translated patches use the same column. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {S T : Set XY} {v : XY}

def Narrow (r : ℝ) (S : Set XY) := ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1+r

theorem Cut.narrow (hs : Shape S) (hu : S ⊆ unit) {r : ℝ} (hr : 0 < r) :
    Cut (Narrow r) S := by
  apply (Cut.floor hs hu (Aff.x.scale r⁻¹)).refine
  rintro T _ hT ⟨j,h⟩
  apply Cut.leaf hT
  intro p hp q hq
  have h₁ := (Int.floor_eq_iff.mp (h p hp)).2
  have h₂ := (Int.floor_eq_iff.mp (h q hq)).1
  have he : r⁻¹*p.1 < r⁻¹*(q.1+r) := by
    rw [mul_add,inv_mul_cancel₀ hr.ne']
    linarith
  exact (mul_lt_mul_iff_right₀ (inv_pos.mpr hr)).mp he

omit [NeZero m] in
theorem narrow_step (hv : 0 < v.1) (hn : Narrow v.1 S) {i j : Fin m}
    {p q : XY} (hp : p ∈ S) (hq : q ∈ S)
    (h : p.1 + (i.val • v).1 = q.1 + (j.val • v).1) : i = j := by
  rw [Prod.smul_fst,Prod.smul_fst,nsmul_eq_mul,nsmul_eq_mul] at h
  have h₁ := hn p hp q hq
  have h₂ := hn q hq p hp
  rcases lt_trichotomy i.val j.val with h'|h'|h'
  · have he : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h'
    exfalso; nlinarith
  · exact Fin.ext h'
  have he : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h'
  exfalso; nlinarith

theorem make_track (hv : 0 < v.1) (hs : Shape S) (hu : S ⊆ unit) (hne : S.Nonempty)
    (hn : Narrow v.1 S) (ha : ∀ k : Fin m, Placed (k.val • v) S) :
    ∃ T : Track m v, T.patch = S := by
  obtain ⟨a,ha'⟩ := hne
  unfold Placed at ha
  choose i j h using ha
  have h₁ (k : Fin m) (p : XY) (hp : p ∈ S) : ⌊p.1+(k.val • v).1⌋ = i k := by
    have hb : 0 ≤ p.1+(k.val • v).1 - i k ∧ p.1+(k.val • v).1 - i k < 1 :=
      (h k p hp).1
    exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have h₂ : j 0 = 0 := by
    have hb := (h 0 a ha').2
    have he := (hu ha').2
    simp only [Fin.val_zero,zero_smul,add_zero,Prod.snd_sub,vec] at hb
    have : (j 0 : ℝ) < 1 ∧ -1 < (j 0 : ℝ) := by constructor <;> linarith
    have hj : j 0 < 1 ∧ -1 < j 0 := by exact_mod_cast this
    omega
  have hi (k : Fin m) : ((i k).toNat : ℤ) = i k := by
    rw [← h₁ k a ha']
    apply Int.toNat_of_nonneg
    rw [Int.floor_nonneg,Prod.smul_fst,nsmul_eq_mul]
    exact add_nonneg (hu ha').1.1 (mul_nonneg (by positivity) hv.le)
  refine ⟨⟨S,hs,fun k => (i k).toNat,j,?_,h₂,?_,?_⟩,rfl⟩
  · have hx := h₁ 0 a ha'
    simp only [Fin.val_zero,zero_smul,Prod.fst_zero,add_zero] at hx
    rw [← hx,Int.floor_eq_zero_iff.mpr (hu ha').1]; rfl
  · intro k
    rw [hi]
    rintro _ ⟨p,hp,rfl⟩
    dsimp only
    rw [← add_sub_assoc]
    exact h k p hp
  intro k l hne he
  rw [disjoint_left]
  rintro t ⟨p,hp,rfl⟩ ⟨q,hq,hq'⟩
  apply hne
  apply narrow_step hv hn hp hq
  have eq := congrArg Prod.fst hq'
  simp only [Prod.fst_add,Prod.fst_sub,vec,he] at eq
  linarith

end RegularDissection.Bands
