import RegularDissection.OscLinear28
open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m : ℕ}

/-- A single position at every physical label is a finite combination
    of the edge probes used in the absolute bound. -/
theorem probe (hm : 0 < m) {c : ℤ → ℝ} {b : ℤ → ℂ}
    (pc : ∀ i j : ℤ, (m:ℤ) ∣ j-i → c j = c i)
    (pb : ∀ i j : ℤ, (m:ℤ) ∣ j-i → b j = b i) :
    (fun j x => if x=b j then c j else 0) =
      fun j x => ∑ i : Fin m, c i.val * hit m i.val (b i.val) j x := by
  funext j x
  have pm : (0:ℤ) < m := by omega
  have pos := Int.emod_nonneg j pm.ne'
  have lt := Int.emod_lt_of_pos j pm
  let u : Fin m := ⟨(j % (m:ℤ)).toNat,by omega⟩
  have rem : (u.val:ℤ) = j % (m:ℤ) := Int.toNat_of_nonneg pos
  have eu : (m:ℤ) ∣ j-u.val := by
    apply Int.modEq_iff_dvd.mp
    unfold Int.ModEq
    rw [rem,Int.emod_emod]
  rw [sum_eq_single u]
  · rw [pc _ _ eu,pb _ _ eu]
    simp [hit,eu]
  · intro i _ ne
    have t : ¬ (m:ℤ) ∣ j-i.val := by
      intro a
      have h := Int.modEq_iff_dvd.mpr a
      unfold Int.ModEq at h
      rw [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ i.val) (by omega)] at h
      exact ne (Fin.ext (by omega))
    simp [hit,t]
  · simp

theorem circle_period (ht : (m:ℝ)*G.t = 2*Real.pi)
    (i j : ℤ) (d : (m:ℤ) ∣ j-i) : ray G.z G.t j = ray G.z G.t i := by
  obtain ⟨n,hn⟩ := d
  have e : j = i + m*n := by omega
  have v : (j:ℝ)*G.t = (i:ℝ)*G.t + (n:ℝ)*(2*Real.pi) := by
    rw [e,← ht]
    push_cast
    ring
  unfold ray dir
  rw [v,Direct.add]
  have w : turn ((n:ℝ)*(2*Real.pi))=1 := by
    unfold turn
    push_cast
    rw [mul_assoc,Complex.exp_intCast_mul,Complex.exp_two_pi_mul_I,one_zpow]
  rw [w,mul_one]

end RegularDissection.Frame.Central.Schedule
