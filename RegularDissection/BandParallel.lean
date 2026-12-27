import RegularDissection.BandUnpad

/-! Between two parallel lines there is no lower bound on the height
needed when one sloping step has horizontal projection one. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} {v : XY} {D : Set XY} {a t : ℝ}

theorem parallel_band (l r a t : ℝ) :
    band l r (tilted a 0) (tilted a 0) t =
      {p | p ∈ zone l r ∧ 0 ≤ a*p.1+p.2 ∧ a*p.1+p.2 < t} := by
  ext p
  simp only [band,tilted,down,mem_ofPred_eq,not_lt]
  rw [← add_sub_assoc,sub_neg]

theorem parallel_shape (l r a t : ℝ) :
    Shape (band l r (tilted a 0) (tilted a 0) t) := by
  rw [parallel_band]
  have hh := (Aff.x.scale a).add Aff.y
  exact (zone_shape l r).inter (((Aff.const 0).le hh).inter (hh.lt (.const t)))

theorem parallel_row (m : ℕ) (hv : v ∈ D) (hx : v.1 = 1) (ha : a*v.1+v.2=0)
    (ht : 0 ≤ t) (x : ℝ) :
    Layer m D x (x+m) (tilted a 0) (tilted a 0) t := by
  have he (p : XY) (i : ℕ) :
      (p+i • v).1 = p.1+i ∧ a*(p+i • v).1+(p+i • v).2 = a*p.1+p.2 := by
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
    simp only [nsmul_eq_mul]
    exact ⟨by rw [hx,mul_one], by linear_combination (i:ℝ) * ha⟩
  constructor
  · intro p _ hp
    simp only [tilted,mem_ofPred_eq,down] at hp ⊢
    linarith
  refine .bar hv (parallel_shape x (x+1) a t) ?_ ?_ ?_
  · intro p hp i
    rw [parallel_band] at hp ⊢
    rw [mem_ofPred_eq,(he p i).2]
    refine ⟨?_,hp.2⟩
    have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    rw [zone,mem_ofPred_eq,(he p i).1]
    constructor <;> linarith [hp.1.1,hp.1.2,Nat.cast_nonneg (α := ℝ) i.val]
  · intro p hp
    rw [parallel_band] at hp
    have hz : (p.1-x,0) ∈ zone 0 m := ⟨sub_nonneg.mpr hp.1.1,
      by dsimp only; linarith [hp.1.2]⟩
    obtain ⟨i,hi,q,hq,j,hc⟩ := cell_repr hz
    have hb := cell_range (i := i) hq j
    rw [← hc] at hb
    dsimp only at hb
    let z := p-i • v
    have heq : z+i • v = p := sub_add_cancel _ _
    refine ⟨z,?_,⟨i,hi⟩,heq⟩
    have hs := he z i
    rw [heq] at hs
    rw [parallel_band,mem_ofPred_eq,← hs.2]
    exact ⟨⟨by linarith [hs.1,hb.1],by linarith [hs.1,hb.2]⟩,hp.2⟩
  intro p hp q hq i j hu
  rw [parallel_band] at hp hq
  have hf := congrArg Prod.fst hu
  rw [(he _ _).1,(he _ _).1] at hf
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h|h|h
  · have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    linarith [hp.1.2,hq.1.1]
  · exact h
  have h' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
  linarith [hq.1.2,hp.1.1]

theorem parallel_many (m : ℕ) (hv : v ∈ D) (hx : v.1 = 1) (ha : a*v.1+v.2=0)
    (ht : 0 ≤ t) (k : ℕ) :
    Layer m D 0 (↑m*↑k) (tilted a 0) (tilted a 0) t := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,mul_zero]
    have he : band 0 0 (tilted a 0) (tilted a 0) t = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hp => (not_lt.mpr hp.1.1) hp.1.2
    exact ⟨fun _ hp => ((not_lt.mpr hp.1) hp.2).elim,by rw [he]; exact .empty⟩
  | succ k ih =>
    rw [Nat.cast_succ,mul_add,mul_one]
    exact ih.join (parallel_row m hv hx ha ht _) (by positivity) (by simp)

end RegularDissection.Bands
