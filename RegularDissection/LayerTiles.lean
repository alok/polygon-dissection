import RegularDissection.LayerMoves

/-! The two placements of a corner tile. -/
namespace RegularDissection.Tri
open Set
variable {m n : ℕ}

theorem top_pos (hm : 2 ≤ m) (x : ℤ) : 0 ≤ top m x := by
  unfold top; split_ifs <;> omega

theorem Realized.flat (hm : 2 ≤ m) (i : ℤ) :
    Realized m (List.replicate (m-2) i ++ [i,i]) (List.replicate (m-2) i ++ [i-1,i+1]) := by
  have hlen : (List.replicate (m-2) i ++ [i,i]).length = m := by simp; omega
  refine ⟨by simp,fun _ => i,fun x => top m x + i,?_,?_,?_,?_⟩
  · rw [show [i,i] = List.replicate 2 i from rfl,← List.replicate_add]
    exact Profile.constant _ _ _
  · intro x hx
    have h : x < m := by simp at hx; omega
    by_cases h₁ : x < (List.replicate (m-2) i).length
    · rw [List.getElem_append_left h₁,List.getElem_replicate]
      rw [List.length_replicate] at h₁
      simp [top,show (x:ℤ) ≠ m-1 by omega,show (x:ℤ) ≠ m-2 by omega]
    rw [List.getElem_append_right (le_of_not_gt h₁)]
    simp only [List.length_replicate] at h₁ ⊢
    by_cases h₂ : x = m-2
    · have he : (x:ℤ) = m-2 := by omega
      simp only [show x-(m-2)=0 by omega,List.getElem_cons_zero,top,he,
        ite_eq_right (show (m:ℤ)-2 ≠ m-1 by omega),ite_true]
      rw [show (m:ℤ)-1+i=m+(i-1) by omega]
      exact Int.add_modEq_left
    have he : (x:ℤ) = m-1 := by omega
    simp [show x-(m-2)=1 by omega,top,he,add_comm]
  · exact fun x _ => le_add_of_nonneg_left (top_pos hm x)
  rw [hlen]
  simpa only [Pi.zero_apply,zero_add] using panel_shift i (Layout.corner (m := m))

theorem tilted (m : ℕ) (i : ℤ) :
    Layout m (panel m (fun x => i-x) (fun x => i-x + top m (m-1-x))) := by
  let v : Point := (m-1,i-(m-1))
  have he : panel m (fun x => i-x) (fun x => i-x + top m (m-1-x)) =
      (v+·) '' (swap '' corner m) := by
    ext ⟨x,y⟩
    have hin (p : Point) : p ∈ swap '' corner m ↔ swap p ∈ corner m := by
      have hs (q : Point) : swap (swap q) = q := by simp [swap]
      constructor
      · rintro ⟨q,hq,rfl⟩; rwa [hs]
      exact fun h => ⟨_,h,hs _⟩
    rw [shift_mem,hin]
    simp only [panel,corner,Col,swap,mem_ofPred_eq,v,Prod.fst_sub,Prod.snd_sub,neg_sub,
      Pi.zero_apply]
    omega
  rw [he]; exact Layout.corner.swap.shift _

theorem Realized.slope (hm : 2 ≤ m) (i : ℤ) :
    Realized m ([i,i-1] ++ stair (i-2) (m-2)) ([i+1,i-2] ++ stair (i-2) (m-2)) := by
  have h : [i,i-1] ++ stair (i-2) (m-2) = stair i m := by
    conv => rhs; rw [show m=2+(m-2) by omega,stair_add]
    simp [stair]
  rw [h]
  refine ⟨by simp; omega,_,fun x => i-x + top m (m-1-x),Profile.stair m m i,?_,?_,?_⟩
  · intro x hx
    match x with
    | 0 => simp [top]
    | 1 =>
      simp only [List.cons_append,List.getElem_cons_succ,List.getElem_cons_zero,Nat.cast_one,
        top,ite_eq_right (show (m:ℤ)-2 ≠ m-1 by omega),
        show (m:ℤ)-1-1=m-2 by omega,ite_true]
      rw [show i-1+((m:ℤ)-1) = i-2+m by omega]; exact Int.add_modEq_right
    | x+2 =>
      have he : i - ((x+2:ℕ):ℤ) + top m (m-1-((x+2:ℕ):ℤ)) = i-2-x+m := by
        unfold top; split_ifs <;> omega
      simp only [List.cons_append,List.nil_append,List.getElem_cons_succ,he]
      exact Int.add_modEq_right.trans (Profile.stair m (m-2) (i-2) x (by simp at hx ⊢; omega))
  · exact fun _ _ => le_add_of_nonneg_right (top_pos hm _)
  rw [stair_length]
  exact tilted _ _

end RegularDissection.Tri
