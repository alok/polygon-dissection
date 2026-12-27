import RegularDissection.LayerGlue

/-! Moves using only bars or rigid motions. -/
namespace RegularDissection.Tri
open Set
variable {m n : ℕ} {u v : Word}

theorem Realized.refl (m : ℕ) (u : Word) : Realized m u u := by
  let f : Height := fun x => u[x.toNat]?.getD 0
  have hf : Profile m u f := by
    intro i hi
    simp [f,hi]
  exact ⟨rfl,f,f,hf,hf,fun _ _ => le_rfl,panel_empty _ _ _⟩

theorem Realized.residue {i j : ℤ} (h : i ≡ j [ZMOD m]) : Realized m [i] [j] := by
  refine ⟨rfl,fun _ => i,fun _ => i,Profile.constant m 1 i,?_,fun _ _ => le_rfl,panel_empty _ _ _⟩
  intro k hk
  have he : k = 0 := by simp at hk; omega
  subst k
  exact h

theorem Realized.block (hm : 0 < m) (i j : ℤ) :
    Realized m (List.replicate m i) (List.replicate m j) := by
  obtain ⟨r,hr,hl⟩ := raise_to hm 1 (fun _ => i) (fun _ => j)
  have h : i ≤ j+r := hl 0 (by unfold Col; norm_num)
  refine ⟨by simp,_,_,Profile.constant _ _ _,(Profile.constant _ _ _).shift hr,
    fun _ _ => h,?_⟩
  rw [List.length_replicate]
  have hh := panel_shift i (rectangle m (j+r-i).toNat)
  simp only [Pi.zero_apply,zero_add,Int.toNat_of_nonneg (by omega : 0 ≤ j+r-i),
    sub_add_cancel] at hh
  exact hh

theorem panel_flip {f g : Height} (hl : Layout m (panel n f g)) :
    Layout m (panel n (upside n g) (upside n f)) := by
  let v : Point := (n-1,-1)
  have he : panel n (upside n g) (upside n f) = (v+·) '' (Neg.neg '' panel n f g) := by
    ext ⟨x,y⟩
    rw [shift_mem]
    have hneg (p : Point) : p ∈ Neg.neg '' panel n f g ↔ -p ∈ panel n f g := by
      constructor
      · rintro ⟨q,hq,rfl⟩; simpa using hq
      exact fun h => ⟨_,h,neg_neg _⟩
    rw [hneg]
    simp only [panel,Col,mem_ofPred_eq,v,Prod.fst_sub,
      Prod.snd_sub,neg_sub,upside]
    omega
  rw [he]; exact hl.neg.shift v

theorem Realized.flip (hu : Realized m u v) : Realized m (dual v) (dual u) := by
  obtain ⟨e,f,g,hf,hg,hfg,hl⟩ := hu
  refine ⟨by simp [dual,e],_,_,hg.dual,hf.dual,?_,?_⟩
  · simp only [dual,List.length_map,List.length_reverse,← e,upside]
    intro x hx
    exact neg_le_neg (hfg _ (by unfold Col at *; omega))
  simp only [dual,List.length_map,List.length_reverse,← e]
  exact panel_flip hl

end RegularDissection.Tri
