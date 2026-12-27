import RegularDissection.BandTall

/-! A common horizontal scale works for every larger integral multiple,
so different coordinate charts can be synchronized by a common multiple. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} {D : Set XY} {a c w : ℝ}

theorem Paved.wedges (hw : 0 ≤ w) (n : ℕ)
    (h : ∀ i : ℕ, i < n → Paved m D (wedge a (c-a*(w*i)) w)) :
    Paved m D (wedge a c (w*n)) := by
  induction n with
  | zero =>
    have he : wedge a c (w*↑(0:ℕ)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have := hp.1.1.trans_lt hp.1.2
      simp at this
    rw [he]; exact .empty
  | succ n ih =>
    have hl := ih fun i hi => h i (by omega)
    have hr := (h n (by omega)).translate (w*n,0)
    rw [wedge_shift] at hr
    have hb : 0 ≤ w*n := mul_nonneg hw (Nat.cast_nonneg _)
    let S := {p : XY | p ∈ zone (w*n) (w*n+w) ∧ 0 ≤ p.2 ∧ a*p.1+p.2 < c}
    have he : wedge a c (w*(↑(n+1:ℕ))) = wedge a c (w*n) ∪ S := by
      rw [Nat.cast_succ,mul_add,mul_one]
      ext p
      constructor
      · rintro ⟨⟨hx,hy⟩,hp⟩
        rcases lt_or_ge p.1 (w*n) with hs|hs
        · exact .inl ⟨⟨hx,hs⟩,hp⟩
        exact .inr ⟨⟨hs,hy⟩,hp⟩
      rintro (⟨⟨hx,hy⟩,hp⟩|⟨⟨hx,hy⟩,hp⟩)
      · exact ⟨⟨hx,by linarith⟩,hp⟩
      exact ⟨⟨hb.trans hx,hy⟩,hp⟩
    rw [he]
    exact hl.union hr (disjoint_left.mpr fun _ hx hy => (not_le.mpr hx.1.2) hy.1.1)

def trapezium (a h : ℝ) := wedge a (2*a*h) h

variable [NeZero m] {v : XY}

theorem Directions.scale (h : Directions m D v a) (ha : 0 < a) :
    ∃ b : ℕ, 0 < b ∧ (m ∣ b) ∧ ∀ H : ℕ, 0 < H → b ∣ H →
      Paved m D (trapezium a H) := by
  obtain ⟨k,hk,N,hN⟩ := h.tall
  let w := m*k
  have hw : 0 < w := Nat.mul_pos (NeZero.pos m) hk
  obtain ⟨s,hs⟩ := exists_nat_ge (N/a)
  refine ⟨w*(s+1), Nat.mul_pos hw (by omega),
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _,?_⟩
  intro H hH hb
  have hl := Nat.le_of_dvd hH hb
  have hr : (s:ℝ) ≤ H := by
    have := Nat.le_mul_of_pos_left (s+1) hw
    exact_mod_cast (show s ≤ H by omega)
  have h₀ : N ≤ a*H := by rw [mul_comm]; exact (div_le_iff₀ ha).mp (hs.trans hr)
  have hm : w ∣ H := dvd_trans (dvd_mul_right _ _) hb
  obtain ⟨n,rfl⟩ := hm
  rw [trapezium,Nat.cast_mul]
  refine Paved.wedges (Nat.cast_nonneg w) n ?_
  intro i hi
  have hc : (i:ℝ) ≤ n := by exact_mod_cast hi.le
  have he : (w:ℝ)*i ≤ (w:ℝ)*n := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  rw [Nat.cast_mul] at h₀
  have hu := hN (2*a*((w:ℝ)*n)-a*(w*i)) (by nlinarith [mul_le_mul_of_nonneg_left he ha.le])
  have ht : v.1 = 1 ∨ ∃ j : ℕ, 2*a*((w:ℝ)*n)-a*(w*i) = (m:ℝ)*j := by
    rcases h.unit with hv|ha'
    · exact .inl hv
    refine .inr ⟨k*(2*n-i),?_⟩
    unfold w
    rw [ha',Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    ring
  have hn := hu ht
  rwa [show (m:ℝ)*k = w by unfold w; push_cast; rfl] at hn

end RegularDissection.Bands
