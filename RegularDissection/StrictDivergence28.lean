import RegularDissection.StrictDense28

open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct Schedule
variable {α : Type*} [Fintype α] {r : α → ℂ} {f : α → ℂ → ℝ}

/-- Divergence after superposing the layers in the plane. -/
def Balanced (r : α → ℂ) (f : α → ℂ → ℝ) :=
  ∀ x, (∑ a, f a x) = ∑ a, f a (x-r a)

theorem labels_zero {m p : ℕ} (w : Fin m → ℝ)
    (zero : ∀ i, (∑ j ∈ labels m p i, w j) = 0) : ∑ j, w j = 0 := by
  let key := fun j : Fin m => (j.val:ℤ) % p
  have maps : ∀ j ∈ univ, key j ∈ univ.image key := fun j hj => mem_image_of_mem _ hj
  rw [← sum_fiberwise_of_maps_to maps w]
  apply sum_eq_zero
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  have eq : univ.filter (fun k => key k = key j) = labels m p j.val := by
    apply filter_congr
    intro k _
    exact eq_comm.trans Int.modEq_iff_dvd
  rw [eq,zero]

theorem balance_layers {G : Diagram} {m : ℕ} {D : Fin m → ℂ → ℝ}
    (row : ∀ i x, (∑ a ∈ labels m G.p i, D a x) = 0)
    (col : ∀ i y, (∑ a ∈ labels m G.q i, D a (y-ray G.z G.t a.val)) = 0) :
    Balanced (fun a : Fin m => ray G.z G.t a.val) D := by
  intro x
  exact (labels_zero _ (fun i => row i x)).trans (labels_zero _ (fun i => col i x)).symm

theorem Balanced.periodic (bal : Balanced r f)
    (L : AddSubgroup ℂ) [DiscreteTopology L] {T : ℝ}
    (supp : ∀ a x, f a x ≠ 0 → ‖x‖ ≤ T) :
    Balanced r (fun a => periodSum L (f a)) := by
  have fin (a) (x : ℂ) : Summable (fun l : L => f a (x+(l:ℂ))) := by
    obtain ⟨J,h⟩ := lattice_window L x 0 T
    apply summable_of_ne_finset_zero (s:=J)
    intro l hl
    by_contra q
    have p := h l hl 0 norm_zero.le
    rw [add_zero] at p
    exact p.not_ge (supp a _ q)
  intro x
  unfold periodSum
  rw [← Summable.tsum_finsetSum (s:=univ) (f:=fun a (l : L) => f a (x+(l:ℂ)))
    (fun a _ => fin a x),← Summable.tsum_finsetSum (s:=univ)
      (f:=fun a (l : L) => f a (x-r a+(l:ℂ))) (fun a _ => fin a _)]
  apply tsum_congr
  intro l
  exact (bal (x+l)).trans (sum_congr rfl fun i _ => by rw [sub_add_eq_add_sub])

end RegularDissection.Frame.Central
