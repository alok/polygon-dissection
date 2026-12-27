import RegularDissection.BandOffset

/-! In a row with enough columns, any prescribed prefix can be made
from a flat profile, then restored after use. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m]

theorem Moves.extend_prefix {A : Type*} [Zero A] (R : Moves A m) (u : List A) :
    ∃ w, R.act (Moves.pad m u.length) (u++w) := by
  induction u with
  | nil => exact ⟨[],R.refl []⟩
  | cons a u ih =>
    obtain ⟨w,hw⟩ := ih
    let t := List.replicate (m-1) a
    have hm := NeZero.pos m
    have he : List.replicate m a = [a] ++ t := by
      unfold t
      rw [← List.replicate_one,← List.replicate_add,show 1+(m-1) = m by omega]
    have ha : R.act (Moves.pad m 1) ([a] ++ t) := by
      rw [Moves.pad_one,← he]
      exact R.same 0 a
    refine ⟨w++t,?_⟩
    rw [List.length_cons,Nat.add_comm, Moves.pad_add]
    have hb := R.trans (R.slide t u.length) (R.right hw t)
    have hc := R.trans (R.right ha (Moves.pad m u.length)) (by
      rw [List.append_assoc]
      exact R.left hb [a])
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hc

variable {D : Set XY} {v : XY} {a : ℝ}

theorem prefix_axes (m : ℕ) [NeZero m] (u : List Glyph) :
    ∃ w : List Glyph, (u++w).length = m*u.length ∧
      Reach m axes 0 (↑(u++w).length) flat (ground (u++w)) ∧
      Reach m axes 0 (↑(u++w).length) (ground (u++w)) flat := by
  have hn : north ∈ axes := by simp [axes]
  have he : east ∈ axes := by simp [axes]
  let R := physical m hn he
  obtain ⟨w,hw⟩ := R.extend_prefix u
  have hl : (u++w).length = m*u.length := (R.size hw).symm.trans (Moves.pad_len _ _)
  change both m axes (level (m*u.length)) (u++w) at hw
  rw [← hl] at hw
  have ah := hw.1.reach hn
  rw [level_len] at ah
  exact ⟨w,hl,ah.congr (ground_flat _) (agree.refl _ _ _),
    (hw.2.reach hn).congr (agree.refl _ _ _) (ground_flat _)⟩

theorem sloped_prefix (hv : 0 < v.1) (a : ℝ) (n : ℕ) (w : List Glyph) :
    agree 0 (v.1*n) (sloped v.1 a (ground (ramp (-(a*v.1)) 0 n ++ w))) flat := by
  rintro p ⟨hl,hr⟩
  have hz : unshear v.1 a p ∈ zone 0 n := by
    refine ⟨div_nonneg hl hv.le,(div_lt_iff₀ hv).mpr ?_⟩
    rwa [mul_comm]
  have hs := ground_left (ramp (-(a*v.1)) 0 n) w
  rw [ramp_len] at hs
  rw [sloped,mem_preimage,hs _ hz,ground_ramp _ _ _ _ hz]
  have he : v.1*(p.1/v.1) = p.1 := by field_simp
  simp only [flat,tilted,mem_ofPred_eq,unshear,zero_mul,zero_add]
  rw [neg_mul,mul_assoc,he]
  constructor <;> intro h <;> linarith

end RegularDissection.Bands
