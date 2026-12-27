import RegularDissection.ColumnProfile
import RegularDissection.LatticeBars

/-! Only residues matter when two layers meet. Raise the second layer
by a common multiple of the bar length and fill the gaps by bars. -/
namespace RegularDissection.Tri
variable {m n : ℕ} {u v w u' v' : Word}

theorem ceiling (n : ℕ) (f : Height) : ∃ r : ℤ, ∀ x, Col n x → f x ≤ r := by
  induction n with
  | zero => exact ⟨0, fun x hx => by unfold Col at hx; omega⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨max r (f n), ?_⟩
    intro x hx
    by_cases h : x = n
    · rw [h]; exact le_max_right _ _
    exact le_trans (hr x (by unfold Col at *; omega)) (le_max_left _ _)

theorem raise_to (hm : 0 < m) (n : ℕ) (f g : Height) :
    ∃ r : ℤ, (m:ℤ) ∣ r ∧ ∀ x, Col n x → f x ≤ g x+r := by
  obtain ⟨b,hb⟩ := ceiling n (fun x => f x - g x)
  refine ⟨m * max 0 b, dvd_mul_right _ _, ?_⟩
  intro x hx
  have h := hb x hx
  have : max 0 b ≤ (m:ℤ) * max 0 b :=
    le_mul_of_one_le_left (le_max_left _ _) (by omega)
  omega

def Realized (m : ℕ) (u v : Word) : Prop :=
  u.length = v.length ∧ ∃ f g : Height, Profile m u f ∧ Profile m v g ∧
    (∀ x, Col u.length x → f x ≤ g x) ∧ Layout m (panel u.length f g)

theorem Realized.trans (hu : Realized m u v) (hv : Realized m v w) (hm : 0 < m) :
    Realized m u w := by
  obtain ⟨huv,f,g,hf,hg,hfg,hl⟩ := hu
  obtain ⟨hvw,i,j,hi,hj,hij,hr⟩ := hv
  obtain ⟨r,hd,hgi⟩ := raise_to hm v.length g i
  refine ⟨huv.trans hvw,f,_,hf,hj.shift hd,?_ ,?_⟩
  · rw [huv] at hfg ⊢
    exact fun x hx => (hfg x hx).trans ((hgi x hx).trans (add_le_add_left (hij x hx) _))
  rw [huv] at hfg hl ⊢
  have ha : Layout m (panel v.length g (fun x => i x+r)) :=
    vertical hm fun x hx => ⟨hgi x hx,hg.matching (hi.shift hd) x hx⟩
  refine panel_split ?_ hl (panel_split ?_ ha (panel_shift _ hr))
  · intro x hx
    exact ⟨hfg x hx,(hgi x hx).trans (add_le_add_left (hij x hx) _)⟩
  exact fun x hx => ⟨hgi x hx,add_le_add_left (hij x hx) _⟩

theorem Realized.join (hu : Realized m u v) (hv : Realized m u' v') :
    Realized m (u ++ u') (v ++ v') := by
  obtain ⟨e,f,g,hf,hg,hfg,hl⟩ := hu
  obtain ⟨e',i,j,hi,hj,hij,hr⟩ := hv
  refine ⟨by simp [e,e'],_,_,hf.append hi,hg.append hj,?_,?_⟩
  · rw [List.length_append,← e]
    intro x hx
    by_cases h : x < u.length
    · simp only [splice,ite_eq_left h]
      exact hfg _ ⟨hx.1,h⟩
    simp only [splice,ite_eq_right h]
    exact hij _ (by unfold Col at *; omega)
  rw [List.length_append,← e]
  exact panel_append hl hr
    (fun _ hx => ⟨splice_left hx _ _,splice_left hx _ _⟩)
    (fun _ hx => ⟨splice_right hx.1 _ _ _,splice_right hx.1 _ _ _⟩)

end RegularDissection.Tri
