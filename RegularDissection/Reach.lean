import RegularDissection.Moves

/-! A long translation along a fixed line costs no extra depth.
A fixed final offset costs at most its length plus its own margin. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] {D : Steps a b} {u v : Plane}
  {s d c e : ℝ}

omit [NeZero a] [NeZero b] in
theorem behind {x : Plane} {n : ℕ} (hx : deep (a*b) s d x)
    (hy : deep (a*b) s d (x+(n+1) • u)) : deep (a*b) s d (x+n • u) := by
  apply (deep_convex _ _ _).segment_subset hx hy
  rw [mem_segment_iff_sameRay,add_sub_cancel_left,succ_nsmul,← add_assoc,add_sub_cancel_left,
    ← Nat.cast_smul_eq_nsmul ℝ]
  exact SameRay.sameRay_nonneg_smul_left u (Nat.cast_nonneg _)

def Reach (D : Steps a b) (c : ℝ) (u : Plane) :=
  ∀ {s d} {E : Set Plane}, PlaneRule (· ∈ E) →
    (∀ x ∈ E, deep (a*b) s (d+c) x ∧ deep (a*b) s (d+c) (x+u)) →
      D.Linked s d E (move u '' E)

theorem Runs.reach (h : D.Runs c (move u)) : D.Reach c u :=
  fun he hs => h.transport he (fun x hx => (hs x hx).1)

theorem Reach.wider (h : D.Reach c u) (hle : c ≤ e) : D.Reach e u :=
  fun he hs => h he fun x hx => ⟨(hs x hx).1.mono (add_le_add_right hle _),
    (hs x hx).2.mono (add_le_add_right hle _)⟩

theorem Reach.smul (h : D.Reach c u) (n : ℕ) : D.Reach c (n • u) := by
  induction n with
  | zero =>
    intro s d E _ _
    have e : move ((0:ℕ) • u) '' E = E := by simp
    rw [e]; exact Linked.refl
  | succ n ih =>
    intro s d E he hs
    have h₁ (x) (hx : x ∈ E) := behind (hs x hx).1 (hs x hx).2
    have h₂ := ih he (fun x hx => ⟨(hs x hx).1,h₁ x hx⟩)
    have h₃ : D.Linked s d (move (n • u) '' E) (move u '' (move (n • u) '' E)) := by
      apply h (rule_image he _)
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨h₁ x hx,by rw [move_apply,add_assoc,← succ_nsmul]; exact (hs x hx).2⟩
    have ht := h₂.trans h₃
    rw [image_image] at ht
    have eq : (fun x => move u (move (n • u) x)) = ⇑(move ((n+1) • u)) := by
      funext x; simp [succ_nsmul,add_assoc]
    rwa [eq] at ht

theorem Reach.append (h : D.Reach c u) (hv : D.Runs e (move v)) (hc : 0 ≤ c) :
    D.Reach (c + e + ‖v‖) (u+v) := by
  intro s d E he hs
  have he' := hv.nonneg
  have hn := norm_nonneg v
  have hm (x) (hx : x ∈ E) : deep (a*b) s (d+(c+e)) (x+u) := by
    have hh := (hs x hx).2.shift (u := -v) (t := d+(c+e)) (by rw [norm_neg]; linarith)
    rwa [← add_assoc x u,add_neg_cancel_right] at hh
  have h₁ : D.Linked s d E (move u '' E) := h he fun x hx =>
    ⟨(hs x hx).1.mono (by linarith),(hm x hx).mono (by linarith)⟩
  have h₂ : D.Linked s d (move u '' E) (move v '' (move u '' E)) := by
    apply hv.transport (rule_image he _)
    rintro _ ⟨x,hx,rfl⟩
    exact (hm x hx).mono (by linarith)
  rw [image_image] at h₂
  have eq : (fun x => move v (move u x)) = ⇑(move (u+v)) := by
    funext x; exact add_assoc _ _ _
  rw [eq] at h₂
  exact h₁.trans h₂

end RegularDissection.Blocks.Steps
