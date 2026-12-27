import RegularDissection.BandRepeat

/-! Use the completed right half as the extension for the left half,
then restore it. Neither outer edge ever uses a spare column. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {D A B F : Set XY} {v : XY} {a p w : ℝ}

theorem Ends.finish (h : Ends m D a p w) (hb : Borrow m D a p w)
    (hd : north ∈ D) (hp : 0 ≤ p) (hw : p ≤ w) :
    Reach m D (-w) w flat (tilted a 0) := by
  obtain ⟨F,hF,h₁,h₂,h₃⟩ := hb
  have hn := hp.trans hw
  have hs := ((hold_flat hd (-w) (-p)).congr (agree.refl _ _ _)
    (agree.before (by linarith : -p ≤ 0)).symm).join h.1 (by linarith) (by linarith)
  have ha := hs.trans ((hold_flat hd (-w) 0).paste h₁ (by linarith) hn)
  have he : Reach m D (-w) w (splice 0 flat F) (splice 0 (tilted a 0) F) := by
    refine Reach.join (s := p) ?_ ?_ (by linarith) hw
    · refine h.2.congr ?_ ?_
      · exact agree.join (agree.left _ _ _ _).symm
          (hF.symm.trans (agree.right _ _ _ _).symm)
      exact agree.join ((agree.left _ _ _ _).trans (agree.left _ _ _ _).symm)
        ((agree.right _ _ _ _).trans (hF.symm.trans (agree.right _ _ _ _).symm))
    exact h₃.congr (agree.after hp).symm (agree.after hp).symm
  exact (ha.trans he).trans ((hold_tilt hd a 0 (-w) 0).done h₂ (by linarith) hn)

theorem Ends.repeat (h : Ends m D a p w) (ha : Directions m D v a)
    (hp : 0 ≤ p) (hw : Width m w) (n : ℕ) :
    Width m ((↑n+1)*w) ∧ Ends m D a p ((↑n+1)*w) := by
  induction n with
  | zero => simpa using And.intro hw h
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ⟨ih.1.add hw,h.add ih.2 ha hp hw ih.1⟩

theorem Directions.unpadded (h : Directions m D v a) :
    ∃ k : ℕ, 0 < k ∧ Reach m D 0 (↑m*↑k) flat (tilted a 0) := by
  obtain ⟨p,hp,hs⟩ := h.ends
  obtain ⟨L,hL,hb⟩ := h.borrow hp
  have hm : 0 < m := NeZero.pos m
  have hw : Width m (span m) := ⟨m*m,by rw [span,Nat.cast_mul]⟩
  have hw' : 0 < (span m : ℝ) := by unfold span; positivity
  obtain ⟨n,hn⟩ := exists_nat_ge (L/(span m))
  let w := ((n:ℝ)+1)*(span m)
  have hwl : L ≤ w := (div_le_iff₀ hw').mp (hn.trans (by linarith : (n:ℝ) ≤ n+1))
  have hw₀ : 0 < w := by unfold w; positivity
  obtain ⟨h₁,h₂⟩ := hs.repeat h hp hw n
  have ht := h₂.finish (hb.extend h.north_mem hp hL hwl) h.north_mem hp (hL.trans hwl)
  have hu := ht.shift w
  change Reach m D (w + -w) (w+w) _ _ at hu
  rw [add_neg_cancel,slide_flat,slide_tilt,zero_add] at hu
  have hwidth : Width m (w+w) := h₁.add h₁
  have hr := hu.trans (h.adjust hwidth (zero_add _) h₁.int)
  obtain ⟨k,hk⟩ := hwidth
  refine ⟨k,?_,hk ▸ hr⟩
  by_contra! hk'
  have he : k = 0 := by omega
  rw [he,Nat.cast_zero,mul_zero] at hk
  linarith

end RegularDissection.Bands
