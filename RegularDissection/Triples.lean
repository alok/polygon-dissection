import RegularDissection.Arms

/-! Three points can form a straight line or two reflected arms. -/

noncomputable section
open Set Pentagon Filter

namespace RegularDissection

def Direction (n : ℕ) (A u : Plane) := ∃ i : Fin n, spin i A = u ∨ spin i A = -u

variable {n : ℕ} [NeZero n] {u A : Plane} {p : Weight}

theorem Direction.reflected (ha : reflectLinear A = -A) (hu : Direction n A u) :
    Direction n A (reflectLinear u) := by
  obtain ⟨i,hi⟩ := hu
  have he : reflectLinear (spin i A) = spin (-i) (reflectLinear A) := reflect_spin i A
  rw [ha, map_neg] at he
  rcases hi with h | h
  · rw [h] at he
    exact ⟨-i, Or.inr (by rw [he, neg_neg])⟩
  rw [h, map_neg] at he
  exact ⟨-i, Or.inl (neg_injective he.symm)⟩

namespace OrbitTiling

theorem triple (hp : HasRule p) (i j : Fin n) (A : Plane) :
    OrbitTiling n (armMotions n 1 A)
      (p + (shift (spin i A) p + shift (spin j (reflectLinear A)) p)) := by
  simpa [RegularDissection.arms] using arms hp 1 A i j

theorem elbow (ha : reflectLinear A = -A) (hu : Direction n A u) (hp : HasRule p) :
    OrbitTiling n (armMotions n 1 A) (p + (shift u p + shift (reflectLinear u) p)) := by
  obtain ⟨i,hi⟩ := hu
  have he : spin (-i) (reflectLinear A) = reflectLinear (spin i A) := (reflect_spin i A).symm
  rcases hi with h | h
  · rw [← h, ← he]
    exact triple hp i (-i) A
  have he' : spin (-i) A = reflectLinear u := by
    rw [ha, h, map_neg, map_neg] at he
    exact neg_injective he
  have hf : spin i (reflectLinear A) = u := by rw [ha, map_neg, h, neg_neg]
  rw [add_comm (shift u p), ← he', ← hf]
  exact triple hp (-i) i A

theorem line (ha : reflectLinear A = -A) (hu : Direction n A u) (hp : HasRule p) :
    OrbitTiling n (armMotions n 1 A) (p + (shift u p + shift ((2:ℝ) • u) p)) := by
  obtain ⟨i,hi⟩ := hu
  have h := triple (hp.shift u) i i A
  have h₀ : shift (-u) (shift u p) = p := by
    funext x
    simp [shift]
  have h₂ : shift u (shift u p) = shift ((2 : ℝ) • u) p := by
    funext x
    simp only [shift, two_smul, sub_sub]
  rw [ha, map_neg] at h
  rcases hi with h'|h'
  · rw [h', h₀, h₂] at h
    exact h.congr (EventuallyEq.of_eq (by ac_rfl))
  rw [h', neg_neg, h₀, h₂] at h
  exact h.congr (EventuallyEq.of_eq (by ac_rfl))

end OrbitTiling
end RegularDissection
