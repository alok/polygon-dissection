import RegularDissection.DirectLevels28

noncomputable section
namespace RegularDissection.Frame.Direct

/-- The true length T can differ from the chosen annulus midpoint C. -/
theorem inside {T C s h k : ℝ}
    (hs : 0 < s) (hs' : s ≤ 0.01) (hc : |T-C| ≤ s/2)
    (ht : 1 ≤ T) (hh : 0 < h) (hk : 0 < k) (fine : T*(2*h+k) ≤ s/4)
    {m y y₁ y₂ w u : ℂ} (hu : ‖u‖ ≤ 1.02) (hw : ‖w‖ ≤ 2*s)
    (ey : ‖y-w‖ ≤ T*(2*h+k))
    (a : |‖y₁‖-T| ≤ ‖y‖+T*(h/2))
    (b : |‖y₂‖-T| ≤ ‖y‖) (middle : ‖m-y‖ ≤ ‖u‖/1.92+T*(k/2)) :
    ‖m‖ ≤ 0.56 ∧ ‖y‖ ≤ 2.25*s ∧ |‖y₁‖-C| ≤ 3*s ∧ |‖y₂‖-C| ≤ 3*s := by
  have ty : ‖y‖ ≤ 2.25*s := by
    have g := (norm_add_le (y-w) w)
    rw [sub_add_cancel] at g
    linarith
  have lm : ‖u‖/1.92 ≤ 0.53125 := (div_le_iff₀ (by norm_num : (0:ℝ)<1.92)).mpr (by linarith)
  have h₁ := mul_nonneg (show 0 ≤ T by linarith) hh.le
  have h₂ := mul_nonneg (show 0 ≤ T by linarith) hk.le
  have lm' := norm_add_le (m-y) y
  rw [sub_add_cancel] at lm'
  obtain ⟨a₁,a₂⟩ := abs_le.mp a
  obtain ⟨b₁,b₂⟩ := abs_le.mp b
  obtain ⟨c₁,c₂⟩ := abs_le.mp hc
  refine ⟨by linarith only [lm',ty,middle,lm,h₁,fine,hs'],ty,abs_le.mpr ?_,abs_le.mpr ?_⟩
  · constructor <;> linarith only [ty,a₁,a₂,c₁,c₂,h₂,fine,hs]
  · constructor <;> linarith only [ty,b₁,b₂,c₁,c₂,hs]

/-- A label i indexes an edge from source i mod p to target i mod q.
The sets may be actual polygons. Only the cropped disk and annulus
must be available, and source membership of x is checked separately. -/
def Legal (S B : ℤ → Set ℂ) (v : ℤ → ℂ) (i : ℤ) (x y : ℂ) :=
  x ∈ S i ∧ y ∈ B i ∧ y=x+v i

theorem direct {t T C s : ℝ} {p q : ℕ} {z u : ℂ}
    (ht : 0 < t) (hp : 0 < p) (hq : 0 < q) (i : ℤ)
    (hz : ‖z‖=T) (hT : 1 ≤ T) (hu : ‖u‖ ≤ 1.02)
    (hs : 0 < s) (hs' : s ≤ 0.01) (hc : |T-C| ≤ s/2)
    (fine : T*(2*(p*t)+q*t) ≤ s/4)
    (S B : ℤ → Set ℂ) (period : ∀ j, (p:ℤ) ∣ j-i → S j = S i)
    (disk : ∀ j y, ‖y‖ ≤ 0.56 → y ∈ S j)
    (ring : ∀ j y, |‖y‖-C| ≤ 3*s → y ∈ B j) :
    ∃ e f g l : ℤ, sameLayers p q i e f g l ∧
      ∀ x ∈ S i, ‖x+u‖ ≤ 2*s →
      ∃ a m b y : ℂ, Legal S B (ray z t) e x a ∧ Legal S B (ray z t) f m a ∧
        Legal S B (ray z t) g m b ∧ Legal S B (ray z t) l y b ∧ y ∈ S i ∧
        ‖y-(x+u)‖ ≤ T*(2*(p*t)+q*t) := by
  obtain ⟨e,f,g,l,eq,hw⟩ := four ht hp hq i hz hT hu
  refine ⟨e,f,g,l,eq,?_⟩
  intro x hx hx'
  obtain ⟨e₀,e₁,e₂,e₃⟩ := hw x
  obtain ⟨d₁,d₂,a,b⟩ := inside hs hs' hc hT (by positivity) (by positivity)
    fine hu hx' e₀ e₁ e₂ e₃
  have y := d₂.trans (show 2.25*s ≤ 0.56 by linarith)
  rw [← period e eq.1] at hx
  refine ⟨_,_,_,_,⟨hx,ring _ _ a,rfl⟩,⟨disk _ _ d₁,ring _ _ a,?_⟩,
    ⟨disk _ _ d₁,ring _ _ b,rfl⟩,⟨disk _ _ y,ring _ _ b,?_⟩,disk _ _ y,e₀⟩ <;>
    exact (sub_add_cancel _ _).symm

end RegularDissection.Frame.Direct
