import RegularDissection.BandPhysicalRamp

/-! A layer is the region between two lower sets on a half-open
interval. Keeping the width in real coordinates permits a change of
oblique axes in the middle of a construction. -/
noncomputable section
open Set
namespace RegularDissection.Bands

def down (r : ℝ) (p : XY) : XY := (p.1,p.2-r)
def zone (l r : ℝ) := {p : XY | l ≤ p.1 ∧ p.1 < r}

def band (l r : ℝ) (A B : Set XY) (t : ℝ) :=
  {p | p ∈ zone l r ∧ p ∉ A ∧ down t p ∈ B}

structure Layer (m : ℕ) (D : Set XY) (l r : ℝ) (A B : Set XY) (t : ℝ) : Prop where
  inside : ∀ p ∈ zone l r, p ∈ A → down t p ∈ B
  paved : Paved m D (band l r A B t)

def Reach (m : ℕ) (D : Set XY) (l r : ℝ) (A B : Set XY) :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Layer m D l r A B (↑m * ↑n)

def agree (l r : ℝ) (A B : Set XY) := ∀ p ∈ zone l r, p ∈ A ↔ p ∈ B

variable {m : ℕ} {D A B C A' B' : Set XY} {l r s t : ℝ}

theorem zone_shape (l r : ℝ) : Shape (zone l r) :=
  ((Aff.const l).le Aff.x).inter (Aff.x.lt (Aff.const r))

theorem down_add (t s : ℝ) (p : XY) : down s (down t p) = down (t+s) p := by
  unfold down
  simp only [sub_sub]

theorem Layer.congr (h : Layer m D l r A B t) (ha : agree l r A A')
    (hb : agree l r B B') : Layer m D l r A' B' t := by
  refine ⟨fun p hp hx => (hb (down t p) hp).mp (h.inside p hp ((ha p hp).mpr hx)),?_⟩
  have he : band l r A' B' t = band l r A B t := by
    ext p
    by_cases hp : p ∈ zone l r
    · simp only [band,mem_ofPred_eq,ha p hp,hb (down t p) hp]
    simp [band,hp]
  rw [he]
  exact h.paved

theorem Reach.congr (h : Reach m D l r A B) (ha : agree l r A A')
    (hb : agree l r B B') : Reach m D l r A' B' :=
  ⟨h.choose,fun n hn => (h.choose_spec n hn).congr ha hb⟩

theorem Layer.trans (h : Layer m D l r A B t) (g : Layer m D l r B C s) :
    Layer m D l r A C (t+s) := by
  have hu (p : XY) : p ∈ (·+((0,t) : XY)) '' band l r B C s ↔
      p ∈ zone l r ∧ down t p ∉ B ∧ down (t+s) p ∈ C := by
    have he : p ∈ (·+((0,t) : XY)) '' band l r B C s ↔ down t p ∈ band l r B C s := by
      constructor
      · rintro ⟨q,hq,rfl⟩
        simpa [down] using hq
      exact fun hx => ⟨_,hx,by ext <;> simp [down]⟩
    rw [he,band,mem_ofPred_eq,down_add]
    rfl
  have he : band l r A C (t+s) =
      band l r A B t ∪ (·+((0,t) : XY)) '' band l r B C s := by
    ext p
    rw [mem_union,hu]
    constructor
    · rintro ⟨hp,ha,hc⟩
      by_cases hb : down t p ∈ B
      · exact .inl ⟨hp,ha,hb⟩
      exact .inr ⟨hp,hb,hc⟩
    · rintro (⟨hp,ha,hb⟩|⟨hp,hb,hc⟩)
      · exact ⟨hp,ha,by rw [← down_add]; exact g.inside _ hp hb⟩
      exact ⟨hp,fun ha => hb (h.inside _ hp ha),hc⟩
  refine ⟨fun p hp ha => ?_,?_⟩
  · rw [← down_add]
    exact g.inside _ hp (h.inside _ hp ha)
  rw [he]
  exact h.paved.union (g.paved.translate _) (disjoint_left.mpr fun p hx hy =>
    ((hu p).mp hy).2.1 hx.2.2)

theorem Reach.trans (h : Reach m D l r A B) (g : Reach m D l r B C) :
    Reach m D l r A C := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨a+b,fun n hn => ?_⟩
  have he : (m:ℝ) * n = m * (a:ℝ) + m * (↑(n-a) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    ring
  rw [he]
  exact (ha a le_rfl).trans (hb (n-a) (by omega))

end RegularDissection.Bands
