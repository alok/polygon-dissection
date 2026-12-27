import RegularDissection.Neighbours

/-! An edge is determined by its source as an isometry of the centre. -/
noncomputable section
open Pentagon SimpleGraph
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b)

private theorem strip {x y : Node b} {i j : Fin a}
    (h : ∀ p, spin (-high b i) (base a x p) = spin (-high b j) (base a y p)) :
    x = y ∧ i = j := by
  simp only [base_apply,← spin_add] at h
  have hh (p : Plane) : spin (-high b i + low a x.2) p =
      spin (-high b j + low a y.2) p := by
    have ht := h p
    have hz := h 0
    rw [zero_add,zero_add] at hz
    rw [map_add,map_add,hz] at ht
    exact add_right_cancel ht
  have he := spin_injective (n := a*b) (show (!₂[1,0] : Plane) ≠ 0 by
    intro h; have hh := congrArg (fun z : Plane => z 0) h; simp at hh) (hh _)
  have hy : x.2 = y.2 := by
    have h₁ := congrArg (layer a b) he
    simpa using h₁
  rw [hy] at he
  have hi := high_injective (neg_injective (add_right_cancel he))
  refine ⟨Prod.ext ?_ hy,hi⟩
  have h₀ := h 0
  rw [zero_add,zero_add,hy,hi] at h₀
  exact (spin _).injective h₀

private theorem opposite {x y : Node b} {i j : Fin a}
    (h : D.source x (false,i,false) = D.source y (false,j,true)) : False := by
  have hem (p : Plane) : spin (-(high b i) + low a x.2) p =
      spin (-(1 : Fin (a*b)) + -(-high b j + low a y.2)) (reflectLinear p) := by
    have he (p : Plane) := DFunLike.congr_fun h p
    simp only [source_apply,false_out,true_out,back_apply,base_apply,← spin_add,reflect_index] at he
    have ht := he p
    have hz := he 0
    rw [zero_add,zero_add] at hz
    rw [map_add,map_add,map_add,hz,add_sub_assoc] at ht
    exact add_right_cancel ht
  have h₁ := hem (!₂[1,0])
  have hr : reflectLinear !₂[1,0] = !₂[1,0] := by
    change reflectIsometry _ = _
    apply Pentagon.Plane.ext <;> simp
  rw [hr] at h₁
  have he := spin_injective (n := a*b) (show (!₂[1,0] : Plane) ≠ 0 by
    intro h; have hh := congrArg (fun z : Plane => z 0) h; simp at hh) h₁
  have h₂ := hem !₂[0,1]
  rw [he] at h₂
  have hv : (!₂[0,1] : Plane) = reflectIsometry !₂[0,1] := (spin _).injective h₂
  have hf := congrArg (fun z : Plane => z 1) hv
  simp at hf
  norm_num at hf

theorem out_unique {x y : Node b} {i j : Index a}
    (h : D.source x (false,i) = D.source y (false,j)) : x = y ∧ i = j := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩
  · obtain ⟨rfl,rfl⟩ := strip (x := x) (y := y) (i := i) (j := j) (DFunLike.congr_fun h)
    exact ⟨rfl,rfl⟩
  · exact (D.opposite h).elim
  · exact (D.opposite h.symm).elim
  have he (p : Plane) := DFunLike.congr_fun h p
  obtain ⟨rfl,rfl⟩ := strip (x := x) (y := y) (i := i) (j := j)
    (fun p => reflectLinear.injective (D.G.symm.injective (he p)))
  exact ⟨rfl,rfl⟩

theorem edge_congr (H : SimpleGraph (Node b)) {x y : Node b} {t u : Label a}
    (h : D.source x t = D.source y u) :
    H.Adj x (D.neighbor x t) ↔ H.Adj y (D.neighbor y u) := by
  rcases t with ⟨_|_,i⟩ <;> rcases u with ⟨_|_,j⟩
  · obtain ⟨rfl,rfl⟩ := D.out_unique h
    rfl
  · rw [D.before] at h
    obtain ⟨h₁,h₂⟩ := D.out_unique h
    rw [outgoing,h₁,h₂,incoming,D.model.forward_backward,adj_comm]
  · rw [D.before] at h
    obtain ⟨h₁,h₂⟩ := D.out_unique h
    rw [outgoing,← h₁,← h₂,incoming,D.model.forward_backward,adj_comm]
  rw [D.before,D.before] at h
  obtain ⟨h₁,h₂⟩ := D.out_unique h
  have h₃ := congrArg₂ D.model.forward h₁ h₂
  rw [incoming,incoming,D.model.forward_backward,D.model.forward_backward] at h₃
  exact iff_of_eq (congrArg₂ H.Adj h₃ h₁)

end RegularDissection.Blocks.Steps
