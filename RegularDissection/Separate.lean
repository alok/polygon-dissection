import RegularDissection.RimStrips

/-! One comparison reads the label at either end. The free interval in
layer e-1 is filled by the image of the middle strip in layer e. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Blocks.Steps.Picks.Lines
open Wedge
variable {a b : ℕ} [NeZero a] [NeZero b] {D : Steps a b} {p : Picks D}
    (q : p.Lines) {s l : ℝ}

def which (j : Fin b) (B t : ℝ) : Idx b :=
  if t < 0 then some (j,true) else if t < B then none else some (j,false)

theorem extra_nonneg (j : Fin b) : 0 ≤ q.extra j := by
  unfold extra; split; exact q.nonneg; exact le_rfl

theorem read_start (i : Idx b) {x : Plane} (hx : x ∈ q.half s i) :
    which (q.src i) (q.extra (q.src i)) (q.side s (q.src i) x) = i := by
  rcases i with _|⟨j,_|_⟩
  · obtain ⟨hl,hr⟩ := hx
    simp only [which,src,extra,↓reduceIte,ite_eq_right (not_lt.mpr hl),ite_eq_left hr]
  · change q.extra j ≤ q.side s j x at hx
    have hn := (q.extra_nonneg j).trans hx
    rw [src,which,ite_eq_right (not_lt.mpr hn),ite_eq_right (not_lt.mpr hx)]
  change q.side s j x < 0 at hx
  rw [src,which,ite_eq_left hx]

theorem single (s l : ℝ) : (q.arrows s l).Single := by
  intro i j x h hi hj
  change q.src i = q.src j at h
  have h₁ := q.read_start (s := s) i (x := x) hi.2.2
  have h₂ := q.read_start (s := s) j (x := x) hj.2.2
  rw [h] at h₁
  exact h₁.symm.trans h₂

def vacancy (j : Fin b) := if j = q.e then 0 else q.width

theorem room (j : Fin b) : q.vacancy j + q.changeU j (p.R j) ≤
    q.extra j + q.changeU j (p.L j) := by
  by_cases he : j = q.e
  · subst j
    simp only [vacancy,extra,↓reduceIte,changeU]
    have h := q.close
    unfold gap at h
    linarith
  simp only [vacancy,extra,ite_eq_right he,changeU]
  have h := q.space j he
  unfold gap at h
  linarith

def decode (s : ℝ) (k : Fin b) (y : Plane) :=
  which (k-1) (q.vacancy (k-1)) (q.side s (k-1) y - q.changeU (k-1) (p.R (k-1)))

theorem read_stop (i : Idx b) {x : Plane} (hx : x ∈ q.half s i) :
    q.decode s (q.dst i) (x+q.step i) = i := by
  rcases i with _|⟨j,_|_⟩
  · obtain ⟨hl,hr⟩ := hx
    have he := not_two D.layers q.e
    have hq := q.parallel (hl.trans_lt hr)
    have e : q.side s (q.e-1-1) (x+q.w) - q.changeU (q.e-1-1) (p.R (q.e-1-1)) =
        q.side s q.e x := by
      rw [side_add]
      simp only [side,centre,ite_eq_right (Ne.symm he),↓reduceIte,hq]
      ring
    rw [decode,dst,step,e,which,vacancy,ite_eq_right he,ite_eq_right (not_lt.mpr hl),
      ite_eq_left hr]
  · change q.extra j ≤ q.side s j x at hx
    have ht : 0 ≤ q.vacancy j := by unfold vacancy; split; exact le_rfl; exact q.nonneg
    have he : q.vacancy j ≤ q.side s j x + q.changeU j (p.L j) - q.changeU j (p.R j) := by
      linarith [q.room j]
    rw [decode,dst,step,add_sub_cancel_right,side_add,which,
      ite_eq_right (not_lt.mpr (ht.trans he)),ite_eq_right (not_lt.mpr he)]
  change q.side s j x < 0 at hx
  rw [decode,dst,step,add_sub_cancel_right,side_add,add_sub_cancel_right,which,ite_eq_left hx]

theorem injective (s l : ℝ) : (q.arrows s l).DisjointImages := by
  rintro i j z h ⟨x,hx,he⟩ ⟨y,hy,hf⟩
  change q.dst i = q.dst j at h
  change x+q.step i = z at he
  change y+q.step j = z at hf
  have h₁ := q.read_stop (s := s) i (x := x) hx.2.2
  have h₂ := q.read_stop (s := s) j (x := y) hy.2.2
  rw [h,he] at h₁
  rw [hf] at h₂
  exact h₁.symm.trans h₂

end RegularDissection.Blocks.Steps.Picks.Lines
