import RegularDissection.ResiduePatterns
import RegularDissection.Edges

/-! A direction of class c offers the two labels c and c-d, where reflection
sends the common step to a rotation in class d. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Residues
open Blocks Unified
variable {a b : ℕ} [NeZero a] [NeZero b] {A v : Plane} {c d : Fin b}

def direction (a : ℕ) [NeZero a] (A : Plane) (c : Fin b) (v : Plane) :=
  ∃ i : Fin (a*b), layer a b i = c ∧ spin i A = v

theorem direction.offer (hv : direction a A c v) (hd : direction a A d (reflectLinear A))
    (e : Bool) : ∃ i : Fin (a*b), layer a b i = (if e then c-d else c) ∧ step A e i = v := by
  obtain ⟨j,hj,rfl⟩ := hv
  obtain ⟨k,hk,he⟩ := hd
  cases e
  · exact ⟨j,hj,rfl⟩
  refine ⟨j-k,by simp [hj,hk],?_⟩
  change spin (j-k) (reflectLinear A) = _
  rw [← he,← spin_add,sub_add_cancel]

theorem direction.neg (hv : direction a A c v) (ha : Even a) :
    direction a A c (-v) := by
  obtain ⟨i,hi,rfl⟩ := hv
  obtain ⟨k,hk⟩ := ha
  have he : ∃ j : Fin a, ∀ x, spin j x = -x := by
    have hh : 0 < a := NeZero.pos a
    refine ⟨⟨k,by omega⟩,fun x => ?_⟩
    have ha' : (0:ℝ) < a := by exact_mod_cast hh
    have ht : 2 * Real.pi * (k : ℝ) / a = Real.pi := by
      have hk' : (a:ℝ) = k+k := by exact_mod_cast hk
      field_simp
      rw [hk']
      ring
    rw [spin,ht]
    apply Pentagon.Plane.ext <;> simp
  obtain ⟨j,hj⟩ := he
  exact ⟨high b j + i,by simp [hi],by rw [spin_add,high_spin,hj]⟩

theorem direction.scale (hv : direction a A c v) (t : ℝ) :
    direction a (t • A) c (t • v) := by
  obtain ⟨j,hj,rfl⟩ := hv
  exact ⟨j,hj,map_smul _ _ _⟩

end RegularDissection.Residues
