import RegularDissection.PairOrbit

/-! Add collinear triples to the boundary only. They are not moved as pieces. -/
noncomputable section
open Pentagon
open OddFour (root polygon)
namespace RegularDissection.Whole
open Seven Glide

theorem flat_loop {a b c : ℂ} {E : ℂ → ℂ → ℤ}
    (hl : ∀ p u, Along E p u) (he : ∀ x y, E x y = - E y x)
    (h : side a b c = 0) : loop E a b c = 0 := by
  have hv : ∃ w, OnLine c w a ∧ OnLine c w b := by
    unfold side area at h
    by_cases hx : (a-c).re = 0
    · by_cases hy : (a-c).im = 0
      · have ha : a-c = 0 := Complex.ext hx hy
        exact ⟨b-c,⟨0,by simp [sub_eq_zero.mp ha]⟩,⟨1,by simp⟩⟩
      · have hb : (b-c).re = 0 := by
          rw [hx,zero_mul,zero_sub,neg_eq_zero] at h
          exact (mul_eq_zero.mp h).resolve_left hy
        refine ⟨a-c,⟨1,by simp⟩,⟨(b-c).im/(a-c).im,?_⟩⟩
        rw [← sub_eq_iff_eq_add']
        apply Complex.ext <;>
          simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hx,hb,
            mul_zero,zero_mul,sub_zero,add_zero,div_mul_cancel₀ _ hy]
    · refine ⟨a-c,⟨1,by simp⟩,⟨(b-c).re/(a-c).re,?_⟩⟩
      rw [← sub_eq_iff_eq_add']
      apply Complex.ext
      · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        field_simp
      · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
        field_simp
        linarith
  obtain ⟨w,ha,hb⟩ := hv
  rw [loop,hl c w b c a hb ⟨0,by simp⟩ ha,he b a,neg_add_cancel]

def signed (r : ℂ) (x : Tr) := side (pt r x.1) (pt r x.2.1) (pt r x.2.2)

theorem lines_zero {u : Circle} {E : ℂ → ℂ → ℤ} {Z : List Tr}
    (hl : ∀ p w, Along E p w) (he : ∀ a b, E a b = -E b a)
    (hz : ∀ x ∈ Z, signed u x = 0) :
    trace u E (Z.flatMap (triangle base)) = 0 := by
  induction Z with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih fun y hy => hz y (List.mem_cons_of_mem _ hy)
    rw [List.flatMap_cons,trace_append,ht,add_zero,read_triangle]
    have hf (v : Seed) : val u (base v) = pt u v := by simp [val,base,pt]
    rw [hf,hf,hf]
    exact flat_loop hl he (hz x List.mem_cons_self)

/-- A list of flat triangles permits independent subdivisions along a line,
even when the subdivision ratios vary with the number of sides. -/
theorem by_pairs_with_lines {d k : ℕ} {u : Circle} {Q Z : List Tr} {M : List Placement}
    (hn : 3 ≤ 2*d) (hk : 0 < k) (hr : (u:ℂ) = root (2*d))
    (h : positive u Q) (hm : ∀ m ∈ M, Fits u m)
    (hz : ∀ x ∈ Z, signed u x = 0)
    (hc : cancel (oddHalf d) (table M Q ++ rim k ++ Z.flatMap (triangle base)) = true) :
    Dissects (polygon (2*d)) (Seven.prototype u Q k hk)
      (fun i => normalized (s := (k:ℝ)) (by positivity) (family u 2 d M i)) := by
  apply Whole.dissect hn hk hr h hm (rim k) (Whole.rim_eq _ _ _)
  intro z
  have hp : (u:ℂ)^d = -1 := by rw [hr]; exact half (by omega)
  have H := rules hp (crossing_reverse z) (crossing_along z)
  have hw := H.balanced (unit_star u) hc
  rwa [trace_append,lines_zero H.line H.rev hz,add_zero] at hw

end RegularDissection.Whole
