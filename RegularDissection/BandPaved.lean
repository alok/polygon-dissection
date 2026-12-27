import RegularDissection.BandRamp

/-! A finite disjoint paving by straight bars in oblique coordinates.
The base of one family of parallel bars can be an arbitrary affine test. -/
noncomputable section
open Set
open scoped Classical
namespace RegularDissection.Bands

def east : XY := (1,0)
def north : XY := (0,1)

inductive Paved (m : ℕ) (D : Set XY) : Set XY → Prop
  | empty : Paved m D ∅
  | union {S T} : Paved m D S → Paved m D T → Disjoint S T → Paved m D (S ∪ T)
  | bar {S T : Set XY} {d : XY} :
      d ∈ D → Shape S →
      (∀ p ∈ S, ∀ i : Fin m, p + i.val • d ∈ T) →
      (∀ z ∈ T, ∃ p ∈ S, ∃ i : Fin m, p + i.val • d = z) →
      (∀ p ∈ S, ∀ q ∈ S, ∀ i j : Fin m, p + i.val • d = q + j.val • d → i = j) →
      Paved m D T

variable {m : ℕ} {D S : Set XY}

theorem Paved.translate (h : Paved m D S) (v : XY) : Paved m D ((·+v) '' S) := by
  induction h with
  | empty => rw [image_empty]; exact .empty
  | union _ _ hd ih ik =>
    rw [image_union]
    refine .union ih ik (disjoint_left.mpr ?_)
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
    exact disjoint_left.mp hd hp (add_right_cancel he ▸ hq)
  | @bar S T d hd hs ins cov uniq =>
    refine .bar hd (hs.push v) ?_ ?_ ?_
    · rintro _ ⟨p,hp,rfl⟩ i
      exact ⟨_,ins p hp i,add_right_comm _ _ _⟩
    · rintro _ ⟨p,hp,rfl⟩
      obtain ⟨q,hq,i,rfl⟩ := cov p hp
      exact ⟨_,⟨q,hq,rfl⟩,i,add_right_comm _ _ _⟩
    · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ i j he
      rw [add_right_comm p v, add_right_comm q v] at he
      exact uniq p hp q hq i j (add_right_cancel he)

def cell (i : ℕ) (p : XY) (j : ℤ) : XY := p + vec i j

theorem cell_inj {i k : ℕ} {p q : XY} {j l : ℤ} (hp : p ∈ unit) (hq : q ∈ unit)
    (he : cell i p j = cell k q l) : i = k ∧ p = q ∧ j = l := by
  obtain ⟨⟨hp₁,hp₂⟩,⟨hp₃,hp₄⟩⟩ := hp
  obtain ⟨⟨hq₁,hq₂⟩,⟨hq₃,hq₄⟩⟩ := hq
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [cell,vec,Prod.fst_add,Prod.snd_add] at hx hy
  have ei : (i : ℤ) = (k : ℤ) := by
    have hi : ⌊p.1 + ((i : ℤ) : ℝ)⌋ = (i : ℤ) := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
    rw [← hi, hx]
    exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have ej : j = l := by
    have hj : ⌊p.2 + (j : ℝ)⌋ = j := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
    rw [← hj, hy]
    exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have hk : i = k := by omega
  subst k l
  exact ⟨rfl,add_right_cancel he,rfl⟩

theorem cell_shift (i : ℕ) (p : XY) (j : ℤ) (a : ℕ) (b : ℤ) :
    cell i p j + vec a b = cell (i+a) p (j+b) := by
  ext <;> simp [cell,vec,add_assoc]

theorem cell_north (i : ℕ) (p : XY) (j : ℤ) (k : ℕ) :
    cell i p j + k • north = cell i p (j+k) := by
  ext <;> simp [cell,vec,north,nsmul_eq_mul,add_assoc]

theorem cell_east (i : ℕ) (p : XY) (j : ℤ) (k : ℕ) :
    cell i p j + k • east = cell (i+k) p j := by
  ext <;> simp [cell,vec,east,nsmul_eq_mul,add_assoc]

def region (n : ℕ) (P : ℕ → XY → ℤ → Prop) : Set XY :=
  {z | ∃ i < n, ∃ p ∈ unit, ∃ j, P i p j ∧ z = cell i p j}

theorem mem_region {n i : ℕ} {p : XY} {j : ℤ} {P : ℕ → XY → ℤ → Prop}
    (hp : p ∈ unit) : cell i p j ∈ region n P ↔ i < n ∧ P i p j := by
  constructor
  · rintro ⟨k,hk,q,hq,l,h,he⟩
    obtain ⟨rfl,rfl,rfl⟩ := cell_inj hp hq he
    exact ⟨hk,h⟩
  exact fun h => ⟨i,h.1,p,hp,j,h.2,rfl⟩

end RegularDissection.Bands
