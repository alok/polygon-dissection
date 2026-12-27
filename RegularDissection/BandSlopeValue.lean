import RegularDissection.BandPeriod

/-! If the sloping step advances one unit horizontally, a translated
bar visits all m positions once. Otherwise we take all m possible
starting columns. A slope of minus one makes the latter sum periodic. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {v : XY}

theorem Track.col_eq (T : Track m v) (hx : v.1 = 1) (hn : T.patch.Nonempty) (k : Fin m) :
    T.col k = k.val := by
  obtain ⟨p,hp⟩ := hn
  have h := (T.inside k (mem_image_of_mem _ hp)).1
  rw [Prod.fst_add,Prod.fst_sub,Prod.smul_fst,nsmul_eq_mul,hx,mul_one] at h
  have hp' := (T.unit_patch hp).1
  change 0 ≤ p.1 + ((k.val:ℝ) - T.col k) ∧ p.1 + ((k.val:ℝ) - T.col k) < 1 at h
  have hm : (T.col k : ℝ) < k.val+1 ∧ (k.val:ℝ) < T.col k+1 := by constructor <;> linarith
  have hi : T.col k < k.val+1 ∧ k.val < T.col k+1 := by exact_mod_cast hm
  omega

namespace System
variable (R : System m)

theorem unit_run (hv : R.accepts v) (hx : v.1 = 1) {a : ℝ} (hl : a*v.1+v.2=0)
    (c d : ℝ) : R.totalSlope a c = R.totalSlope a d := by
  let F := fun b : ℝ => fun S : Set XY =>
    ∑ k : Fin m, R.piece (k.val • v) k.val (incline a b k) S
  have ha : F c unit = F d unit := by
    apply (Cut.ready m (by rw [hx]; norm_num : 0 < v.1) a c d).elim
      (Q := fun S => F c S = F d S)
    · simp [F]
    · intro U V hu hU hV hd h₁ h₂
      have he (b : ℝ) : F b (U ∪ V) = F b U + F b V := by
        simp only [F,R.piece_add _ _ _ hu hU hV hd,Finset.sum_add_distrib]
      rw [he,he,h₁,h₂]
    rintro _ _ _ ⟨⟨T,rfl⟩,hp⟩
    rcases T.patch.eq_empty_or_nonempty with h|h
    · simp [F,h]
    have he := R.bar_change hv hl T 0 (hp 0).1 (hp 0).2
    simpa only [F,T.col_eq hx h,Nat.zero_add] using he
  simpa only [F,piece_unit,totalSlope] using ha

def weighted (v : XY) (c : ℝ) (S : Set XY) :=
  ∑ k : Fin m, ∑ i : Fin m, R.piece (k.val • v) i.val (incline 1 c i) S

theorem weighted_track (T : Track m v) (c : ℝ) :
    R.weighted v c T.patch =
      ∑ i : Fin m, ∑ k : Fin m,
        R.piece (k.val • v) (i.val+T.col k) (incline 1 c (i.val+T.col k)) T.patch := by
  rw [weighted,Finset.sum_comm (f := fun i k : Fin m =>
    R.piece (k.val • v) (i.val+T.col k) (incline 1 c (i.val+T.col k)) T.patch)]
  exact Finset.sum_congr rfl fun k _ => (cycle_nat (fun j => R.piece (k.val • v) j (incline 1 c j) T.patch) (R.piece_period c _ _ T.shape T.unit_patch)
    (T.col k)).symm

theorem unit_slope (hv : R.accepts v) (hx : 0 < v.1) (hl : 1*v.1+v.2=0)
    (c d : ℝ) : m • R.totalSlope 1 c = m • R.totalSlope 1 d := by
  have ha : R.weighted v c unit = R.weighted v d unit := by
    apply (Cut.ready m hx 1 c d).elim (Q := fun S => R.weighted v c S = R.weighted v d S)
    · simp [weighted]
    · intro U V hu hU hV hd h₁ h₂
      have he (b : ℝ) : R.weighted v b (U ∪ V) = R.weighted v b U + R.weighted v b V := by
        simp only [weighted,R.piece_add _ _ _ hu hU hV hd,Finset.sum_add_distrib]
      rw [he,he,h₁,h₂]
    rintro _ _ _ ⟨⟨T,rfl⟩,hp⟩
    rw [R.weighted_track,R.weighted_track]
    exact Finset.sum_congr rfl fun i _ => R.bar_change hv hl T _ (hp i).1 (hp i).2
  simpa [weighted,totalSlope] using ha

end System
end RegularDissection.Bands
