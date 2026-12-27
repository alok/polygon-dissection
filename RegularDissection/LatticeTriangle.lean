import RegularDissection.RepeatStrip

/-! A cyclically symmetric partition into three strips. -/
namespace RegularDissection.Tri
open Set

def triangle (L : ℤ) : Set Point := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ L}

def region (L : ℤ) (h : ℕ) : Set Point := {p | p ∈ triangle L ∧ p.1 < h ∧ h ≤ p.2}

def next (L : ℤ) (S : Set Point) : Set Point := (((L,0) : Point)+·) '' (cycle '' S)

theorem mem_next (x y L : ℤ) (S : Set Point) :
    (x,y) ∈ next L S ↔ (y,L-x-y) ∈ S := by
  rw [next,shift_mem]
  constructor
  · rintro ⟨⟨a,b⟩,h,h'⟩
    simp only [cycle,Prod.mk_sub_mk,Prod.mk.injEq] at h'
    rwa [show y = a by omega,show L-x-a = b by omega]
  exact fun h => ⟨_,h,by simp only [cycle,Prod.mk_sub_mk,Prod.mk.injEq]; omega⟩

theorem triangle_build {m h : ℕ} {L : ℤ} (h₁ : 3*h-3 < L) (h₂ : L < 3*h)
    (hh : Layout m (sloping h (L+1-h))) : Layout m (triangle L) := by
  let A := region L h
  let B := next L A
  let C := next L B
  have hA : Layout m A := by
    have he : A = (((0,(h:ℤ)) : Point)+·) '' sloping h (L+1-h) := by
      ext ⟨x,y⟩
      rw [shift_mem]
      simp only [A,region,triangle,sloping,panel,Col,mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,
        Pi.zero_apply]
      omega
    rw [he]; exact hh.shift _
  have hB : Layout m B := hA.cycle.shift _
  have hC : Layout m C := hB.cycle.shift _
  have ha (x y : ℤ) : (x,y) ∈ A ↔ (x,y) ∈ triangle L ∧ x < h ∧ h ≤ y := Iff.rfl
  have hb (x y : ℤ) : (x,y) ∈ B ↔ (x,y) ∈ triangle L ∧ y < h ∧ h ≤ L-x-y := by
    rw [show B=next L A from rfl,mem_next,ha]
    simp only [triangle,mem_ofPred_eq]; omega
  have hc (x y : ℤ) : (x,y) ∈ C ↔ (x,y) ∈ triangle L ∧ L-x-y < h ∧ h ≤ x := by
    rw [show C=next L B from rfl,mem_next,hb]
    simp only [triangle,mem_ofPred_eq]; omega
  have he : triangle L = A ∪ B ∪ C := by
    ext ⟨x,y⟩
    rw [mem_union,mem_union,ha,hb,hc]
    simp only [triangle,mem_ofPred_eq]; omega
  rw [he]
  apply Layout.union (Layout.union hA hB ?_) hC
  all_goals
    rw [disjoint_left]
    rintro ⟨x,y⟩ hx hy
    simp only [ha,hb,hc,mem_union] at hx hy
    omega

theorem lattice_triangles {m : ℕ} (hm : 2 ≤ m) :
    ∃ N : ℕ, 0 < N ∧ Layout m (triangle (N-1)) ∧ Layout m (triangle (N-2)) := by
  obtain ⟨h,hp,h₁,h₂⟩ := two_strips hm
  refine ⟨3*h,by omega,triangle_build (h := h) (by omega) (by omega) ?_,
    triangle_build (h := h) (by omega) (by omega) ?_⟩
  · rwa [show ((3*h:ℕ):ℤ)-1+1-h=2*h by omega]
  rwa [show ((3*h:ℕ):ℤ)-2+1-h=2*h-1 by omega]

end RegularDissection.Tri
