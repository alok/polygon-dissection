import RegularDissection.WideStrip

/-! Half-open strips in integer coordinates. The three directed axes are
(0,1), (-1,0), and (1,-1). -/
namespace RegularDissection.Tri
open Set

abbrev Point := ℤ × ℤ
abbrev Height := ℤ → ℤ

def Col (n : ℕ) (x : ℤ) := 0 ≤ x ∧ x < n

def panel (n : ℕ) (f g : Height) : Set Point :=
  {p | Col n p.1 ∧ f p.1 ≤ p.2 ∧ p.2 < g p.1}

def top (m : ℕ) (x : ℤ) :=
  if x = (m:ℤ)-1 then (1:ℤ) else if x = (m:ℤ)-2 then m-1 else (m:ℤ)

def bar (m : ℕ) := panel 1 0 (fun _ => m)
def corner (m : ℕ) := panel m 0 (top m)

def cycle (p : Point) : Point := (-p.1-p.2,p.1)
def swap (p : Point) : Point := (-p.1,p.2+p.1)

inductive Layout (m : ℕ) : Set Point → Prop
  | empty : Layout m ∅
  | bar : Layout m (Tri.bar m)
  | corner : Layout m (Tri.corner m)
  | union {S T : Set Point} : Layout m S → Layout m T → Disjoint S T → Layout m (S ∪ T)
  | shift {S : Set Point} : Layout m S → ∀ v : Point, Layout m ((v+·) '' S)
  | cycle {S : Set Point} : Layout m S → Layout m (Tri.cycle '' S)
  | swap {S : Set Point} : Layout m S → Layout m (Tri.swap '' S)
  | neg {S : Set Point} : Layout m S → Layout m (Neg.neg '' S)

variable {m n k : ℕ} {f g h : Height}

theorem panel_split (hn : ∀ x, Col n x → f x ≤ g x ∧ g x ≤ h x)
    (hl : Layout m (panel n f g)) (hu : Layout m (panel n g h)) : Layout m (panel n f h) := by
  have he : panel n f h = panel n f g ∪ panel n g h := by
    ext ⟨x,y⟩
    simp only [panel,mem_ofPred_eq,mem_union]
    by_cases hx : Col n x
    · have := hn x hx; simp only [hx,true_and]; omega
    simp [hx]
  rw [he]
  exact hl.union hu (disjoint_left.mpr fun _ hs ht => (not_lt.mpr ht.2.1) hs.2.2)

theorem shift_mem {v p : Point} {S : Set Point} : p ∈ (v+·) '' S ↔ p-v ∈ S := by
  constructor
  · rintro ⟨q,hq,rfl⟩; simpa using hq
  exact fun h => ⟨_,h,add_sub_cancel _ _⟩

theorem panel_shift (u : ℤ) (hl : Layout m (panel n f g)) :
    Layout m (panel n (fun x => f x+u) (fun x => g x+u)) := by
  have he : panel n (fun x => f x+u) (fun x => g x+u) = (((0,u) : Point)+·) '' panel n f g := by
    ext ⟨x,y⟩
    simp only [shift_mem,panel,mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,sub_zero]
    exact and_congr_right fun _ => by omega
  rw [he]; exact hl.shift _

theorem panel_append {f₁ f₂ g₁ g₂ : Height}
    (hl : Layout m (panel n f₁ g₁)) (hr : Layout m (panel k f₂ g₂))
    (h₁ : ∀ x, Col n x → f x = f₁ x ∧ g x = g₁ x)
    (h₂ : ∀ x, Col k x → f (x+n) = f₂ x ∧ g (x+n) = g₂ x) :
    Layout m (panel (n+k) f g) := by
  let v : Point := (n,0)
  have hv (x y : ℤ) : (x,y) ∈ (v+·) '' panel k f₂ g₂ ↔
      Col k (x-n) ∧ f₂ (x-n) ≤ y ∧ y < g₂ (x-n) := by
    simp only [shift_mem,panel,mem_ofPred_eq,v,Prod.fst_sub,Prod.snd_sub,sub_zero]
  have he : panel (n+k) f g = panel n f₁ g₁ ∪ (v+·) '' panel k f₂ g₂ := by
    ext ⟨x,y⟩
    rw [mem_union,hv]
    simp only [panel,mem_ofPred_eq]
    by_cases hx : x < n
    · by_cases h : 0 ≤ x
      · obtain ⟨e₁,e₂⟩ := h₁ x ⟨h,hx⟩
        rw [e₁,e₂]; unfold Col; omega
      unfold Col; omega
    by_cases h : x-n < k
    · obtain ⟨e₁,e₂⟩ := h₂ (x-n) ⟨by omega,h⟩
      rw [sub_add_cancel] at e₁ e₂
      rw [e₁,e₂]; unfold Col; omega
    unfold Col; omega
  rw [he]
  apply hl.union (hr.shift v)
  rw [disjoint_left]
  rintro ⟨x,y⟩ hx hy
  have := (hv x y).mp hy |>.1.1
  have := hx.1.2
  omega

end RegularDissection.Tri
