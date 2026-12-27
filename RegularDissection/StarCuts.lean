import RegularDissection.StarSpread

/-! No bound on the support of a seed is needed for the short tables.
Five affine comparisons suffice to select the required table. -/
noncomputable section
open Pentagon
open scoped Classical
namespace RegularDissection.Stars
open Radial
variable {a : ℕ} {G : Grid} {δ : ℝ} {p q : Weight} {F : Weight → Weight}

def affineTest (P : Plane → Prop) := OddFour.Rule (fun z => P (complexToPlane z))

theorem split_tile (hf : Linear F) (hp : HasRule p) {P : Plane → Prop} (hr : affineTest P)
    (h : ∀ q : Weight, HasRule q → q ≤ p → ∀ b, Same q P b → tile a G (F q)) :
    tile a G (F p) := by
  have help (S : Plane → Prop) (hs : affineTest S) :
      HasRule (clip S p) ∧ clip S p ≤ p ∧ ∀ x, 0 < clip S p x → S x := by
    refine ⟨(OddFour.Rule.both hs hp).congr ?_,?_,?_⟩
    · intro z
      simp only [clip]
      split <;> simp_all
    · intro x
      unfold clip
      split <;> simp
    · intro x
      unfold clip
      split <;> simp_all
  obtain ⟨h₁,h₂,h₃⟩ := help P hr
  obtain ⟨h₄,h₅,h₆⟩ := help (fun x => ¬P x) (OddFour.Rule.neg hr)
  have hsum : p = clip P p + clip (fun x => ¬P x) p := by
    funext x
    by_cases hx : P x <;> simp [clip,hx]
  rw [hsum,hf]
  exact OrbitTiling.add (h _ h₁ h₂ true (fun x hx => by simp [h₃ x hx]))
    (h _ h₄ h₅ false (fun x hx => by simp [h₆ x hx]))

theorem Same.mono {P : Plane → Prop} {b : Bool} (h : Same p P b) (hq : q ≤ p) :
    Same q P b := fun x hx => h x (lt_of_lt_of_le hx (hq x))

theorem big_test (G : Grid) : affineTest (big G) :=
  (G.first.add G.second).lt (.const 1)
theorem wrap_test (G : Grid) (δ : ℝ) (j : ℕ) : affineTest (wrap G δ j) :=
  G.first.lt (.const _)

def bigger (G : Grid) (δ : ℝ) (l : ℕ) (e : Bool) (x : Plane) :=
  G.p x + G.q x + e.toNat - l*δ < 1

theorem bigger_test (G : Grid) (δ : ℝ) (l : ℕ) (e : Bool) : affineTest (bigger G δ l e) :=
  (((G.first.add G.second).add (.const _)).sub (.const _)).lt (.const _)

theorem layer_eq {l : ℕ} {e b : Bool} (h : Same p (wrap G δ l) e)
    (k : Same p (bigger G δ l e) b) :
    spread G (slide G δ l p) = row G (shift (offset G δ l e) p) b := by
  rw [slide_same h]
  apply spread_same
  intro x hx
  have hh := k (x-offset G δ l e) hx
  rw [offset_eq] at hh
  unfold big
  unfold bigger at hh
  rw [(shifted _ _ _).1,(shifted _ _ _).2] at hh
  exact Iff.trans (by constructor <;> intro <;> linarith) hh

theorem legal_step {b e c : Bool} {x δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hb : x < 1 ↔ b = true) (hc : x + e.toNat - δ < 1 ↔ c = true) :
    legal b e c := by
  cases e
  · simp only [Bool.toNat_false,Nat.cast_zero] at hc
    exact fun h => hc.mp (by linarith [hb.mpr h])
  · simp only [Bool.toNat_true,Nat.cast_one] at hc
    exact fun h => hb.mp (by linarith [hc.mpr h])

variable [NeZero a]

theorem Axes.homogeneous (H : Axes a G δ true) (tables : ShortTables)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hp : HasRule p) (third : Bool)
    {i e j f k : Bool}
    (h₀ : Same p (big G) i)
    (he : Same p (wrap G δ 1) e) (h₁ : Same p (bigger G δ 1 e) j)
    (hf : Same p (wrap G δ 2) f) (h₂ : Same p (bigger G δ 2 f) k) :
    tile a G (pack G δ third p) := by
  by_cases hx : ∃ x, 0 < p x
  · obtain ⟨x,hx⟩ := hx
    have hi := h₀ x hx
    have hj := h₁ x hx
    have hk := h₂ x hx
    have hwe := he x hx
    have hwf := hf x hx
    simp only [big,bigger,wrap,Nat.cast_one,one_mul,Nat.cast_ofNat] at hi hj hk hwe hwf
    have hleg := legal_step hd hd' hi hj
    have hef : e = true → f = true := fun h => hwf.mp (by linarith [hwe.mpr h])
    have hleg' : legal j (f && !e) k := by
      apply legal_step hd hd' hj
      refine Iff.trans ?_ hk
      cases e <;> cases f <;> simp at hef <;> norm_num <;> constructor <;> intro <;> linarith
    rw [pack,spread_same h₀,layer_eq he h₁]
    cases third
    · have hh := H.table hp (tables.1 _ _ _ hleg)
      simp only [target,pair,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        weights_append,first_level] at hh
      simpa only [weights_level,Bool.false_eq_true,ite_false,add_zero] using hh
    · rw [ite_eq_left rfl,layer_eq hf h₂]
      have hh := H.table hp (tables.2 _ _ _ _ _ hleg hef hleg')
      simp only [target,triple,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        weights_append,first_level] at hh
      simpa only [weights_level,add_assoc] using hh
  · have hz : p = 0 := by
      funext x
      exact Nat.eq_zero_of_not_pos fun h => hx ⟨x,h⟩
    have hz' := pack_add G δ third 0 0
    rw [hz,show pack G δ third 0 = 0 by
      apply add_left_cancel (a := pack G δ third 0)
      simpa using hz'.symm]
    exact empty a G

theorem Axes.pack_tile (H : Axes a G δ true) (tables : ShortTables)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hp : HasRule p) (third : Bool) :
    tile a G (pack G δ third p) := by
  refine split_tile (pack_add _ _ _) hp (big_test G) fun q hq _ i hi => ?_
  refine split_tile (pack_add _ _ _) hq (wrap_test G δ 1) fun u hu h₀ e he => ?_
  refine split_tile (pack_add _ _ _) hu (bigger_test G δ 1 e) fun v hv h₁ j hj => ?_
  refine split_tile (pack_add _ _ _) hv (wrap_test G δ 2) fun w hw h₂ f hf => ?_
  refine split_tile (pack_add _ _ _) hw (bigger_test G δ 2 f) fun z hz h₃ k hk => ?_
  exact H.homogeneous tables hd hd' hz third (hi.mono (h₃.trans (h₂.trans (h₁.trans h₀))))
    (he.mono (h₃.trans (h₂.trans h₁))) (hj.mono (h₃.trans h₂)) (hf.mono h₃) hk

end RegularDissection.Stars
