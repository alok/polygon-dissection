import RegularDissection.Boundary

/-! A bound on the loss of depth along a fixed word.
It is independent of the size of the polygon. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] {D : Steps a b}
  {s d c e : ℝ} {g h : Motion} {E : Set Plane}

structure Runs (D : Steps a b) (c : ℝ) (g : Motion) : Prop where
  nonneg : 0 ≤ c
  depth : ∀ {s d x}, deep (a*b) s (d+c) x → deep (a*b) s d (g x)
  transport : ∀ {s d} {E : Set Plane}, PlaneRule (· ∈ E) →
    (∀ x ∈ E, deep (a*b) s (d+c) x) → D.Linked s d E (g '' E)

namespace Runs

theorem trans (hg : D.Runs c g) (hh : D.Runs e h) : D.Runs (e+c) (g.trans h) := by
  refine ⟨add_nonneg hh.nonneg hg.nonneg,?_,?_⟩
  · intro s d x hx
    rw [← add_assoc] at hx
    exact hh.depth (hg.depth hx)
  intro s d E he hE
  have hs : ∀ x ∈ g '' E, deep (a*b) s (d+e) x := by
    rintro _ ⟨x,hx,rfl⟩
    exact hg.depth (by rw [add_assoc]; exact hE _ hx)
  have hr := hg.transport (s := s) (d := d) he
    (fun x hx => (hE x hx).mono (by have := hh.nonneg; linarith))
  have ht := hr.trans (hh.transport (rule_image he g) hs)
  rw [image_image] at ht
  exact ht

theorem wider (h : D.Runs c g) (he : c ≤ e) : D.Runs e g :=
  ⟨h.nonneg.trans he,fun hx => h.depth (hx.mono (add_le_add_right he _)),
    fun hf hs => h.transport hf (fun x hx => (hs x hx).mono (add_le_add_right he _))⟩

theorem go : D.Runs ‖D.v‖ D.G := by
  have h {s d : ℝ} {x} (hx : deep (a*b) s (d+‖D.v‖) x) : deep (a*b) s d (D.G x) :=
    (hx.shift (u := D.v) (t := d) (le_of_eq (add_comm _ _))).spin 1
  exact ⟨norm_nonneg _,h,fun he hs => Linked.go he fun x hx =>
    ⟨(hs x hx).mono (le_add_of_nonneg_right (norm_nonneg _)),h (hs x hx)⟩⟩

theorem back : D.Runs ‖D.v‖ D.G.symm := by
  have h {s d : ℝ} {x} (hx : deep (a*b) s (d+‖D.v‖) x) : deep (a*b) s d (D.G.symm x) := by
    rw [D.back_apply,sub_eq_add_neg]
    exact (hx.spin _).shift (by rw [norm_neg,add_comm])
  refine ⟨norm_nonneg _,h,?_⟩
  intro s d E he hs
  have hh : D.Linked s d (D.G.symm '' E) (D.G '' (D.G.symm '' E)) := by
    apply Linked.go (rule_image he _)
    rintro _ ⟨x,hx,rfl⟩
    rw [IsometryEquiv.apply_symm_apply]
    exact ⟨h (hs x hx),(hs x hx).mono (le_add_of_nonneg_right (norm_nonneg _))⟩
  rw [image_image] at hh
  simpa using hh.symm

theorem high_rotation (i : Fin a) : D.Runs 0 (spin (high b i)).toIsometryEquiv := by
  refine ⟨le_rfl,?_,?_⟩
  · intro s d x hx
    rw [add_zero] at hx
    exact hx.spin _
  intro s d E _ _
  apply Linked.same
  rw [← push_ink]
  have he (x : Plane) : (spin (high b i)).toIsometryEquiv.symm x = spin (-high b i) x :=
    (spin (high b i)).symm_apply_eq.mpr (spin_spin_neg _ _).symm
  funext x
  simp only [copies,push,he,Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · refine (Equiv.sum_comp (Equiv.addLeft i) (fun j => ink E (spin (-high b j) x))).symm.trans ?_
    apply Finset.sum_congr rfl
    intro j _
    change ink E (spin (-high b (i+j)) x) = _
    rw [high_add,neg_add,spin_add]
  refine (Equiv.sum_comp (Equiv.addLeft (-i))
    (fun j => ink E (reflectLinear (spin (-high b j) x)))).symm.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  change ink E (reflectLinear (spin (-high b (-i+j)) x)) = _
  rw [high_add,high_neg,neg_add,neg_neg,spin_add,Steps.reflect_index]

end Runs
end RegularDissection.Blocks.Steps
