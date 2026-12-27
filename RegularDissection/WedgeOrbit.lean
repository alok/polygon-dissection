import RegularDissection.Wedge
import RegularDissection.ModTwo

/-! The half-triangle partition in the orientation of the vertex polygon. -/
noncomputable section
open Set Pentagon Filter
open OddFour (alpha polygon)
open scoped Classical
namespace RegularDissection.Blocks.Wedge
open Fan
variable {n : ℕ} {s : ℝ}

def orbit {M : Type*} [AddCommMonoid M] (n : ℕ) (w : Plane → M) (x : Plane) :=
  ∑ i : Fin n, (w (spin i x) + w (reflectLinear (spin i x)))

private theorem identity (hn : 3 ≤ n) [NeZero n] (x : Plane) :
    reflectLinear (A n (reflectLinear x)) = spin (1 : Fin n) (A n x) := by
  have e : reflectLinear (A n (reflectLinear x)) = linearRotate (alpha n) x := by
    change reflectIsometry (A n (reflectIsometry x)) = _
    apply Pentagon.Plane.ext <;> simp [A]
    ring
  rw [e,spin,A,linearRotate_add]
  apply congrArg (fun t => linearRotate t x)
  rw [Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega),Nat.cast_one]
  unfold alpha
  ring

theorem mark_half (hn : 3 ≤ n) (hs : 0 < s) (x : Plane) :
    mark (K n s) x = mark (half n) (reflectLinear (A n (s⁻¹ • x))) := by
  rw [mark_apply,mark_apply]
  exact if_congr (half_eq hn hs x) rfl rfl

theorem orbit_mark (hn : 3 ≤ n) (hs : 0 < s) (p : Plane) :
    orbit n (mark (K n s)) p = dihedralSum n (mark (half n)) (A n (s⁻¹ • p)) := by
  let _ : NeZero n := ⟨by omega⟩
  have h₁ (i : Fin n) : A n (s⁻¹ • spin i p) = spin i (A n (s⁻¹ • p)) := by
    rw [← map_smul]; exact (spin_commute _ _ _).symm
  have h₂ (i : Fin n) : reflectLinear (A n (s⁻¹ • reflectLinear (spin i p))) =
      spin (1+i) (A n (s⁻¹ • p)) := by
    rw [← map_smul,identity hn,h₁,spin_add]
  rw [orbit,Finset.sum_add_distrib,add_comm,dihedralSum,Pi.add_apply]
  apply congrArg₂ (· + ·)
  · simp only [mark_half hn hs,h₂]
    exact Equiv.sum_comp (Equiv.addLeft 1) (fun i : Fin n => mark (half n) (spin i (A n (s⁻¹ • p))))
  simp only [mark_half hn hs,h₁]
  rfl

theorem cover (hn : 3 ≤ n) (hs : 0 < s) :
    orbit n (ink (K n s)) =ᶠ[residual Plane] ink (enlarged n s) := by
  have h := residual_move (A n).toIsometryEquiv
    (p := fun x => dihedralSum n (mark (half n)) x = mark (frame n) x) (fundamental_count hn)
  filter_upwards [residual_scale (inv_ne_zero hs.ne') h] with x hx
  have hh : A n (s⁻¹ • x) ∈ frame n ↔ x ∈ enlarged n s := by
    change A n (s⁻¹ • x) ∈ (A n) '' polygon n ↔ s⁻¹ • x ∈ polygon n
    exact (A n).injective.mem_set_image
  have hm : mark (frame n) (A n (s⁻¹ • x)) = mark (enlarged n s) x := by
    rw [mark_apply,mark_apply]; exact if_congr hh rfl rfl
  have he := (orbit_mark hn hs x).trans (hx.trans hm)
  simpa only [orbit,Nat.cast_sum,Nat.cast_add,ink_nat] using
    congrArg (Nat.cast : ℕ → ZMod 2) he

end RegularDissection.Blocks.Wedge
