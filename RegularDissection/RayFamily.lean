import RegularDissection.Arms

/-! A single set of n(s+2) motions. The anchor contributes a full
dihedral orbit. The remaining s positions contribute one rotational
orbit each. -/
noncomputable section
open Pentagon Set
namespace RegularDissection.Tri
variable {n s : ℕ} {A : Plane} {p q : Weight}

def rays (n s : ℕ) (A : Plane) :
    (Fin n × Bool) ⊕ (Fin s × Fin n) → (Plane ≃ᵢ Plane)
  | .inl ib => around ib
  | .inr (j,i) =>
    (IsometryEquiv.constVAdd ((j.val+1 : ℝ) • A)).trans (spin i).toIsometryEquiv.symm

theorem ray_total (n s : ℕ) (A : Plane) (p : Weight) :
    total (rays n s A) p = dihedralSum n p +
      ∑ j : Fin s, rotations n (shift ((j.val+1 : ℝ) • A) p) := by
  have he (w : Weight) : rotations n w =
      total (fun i : Fin n => (spin i).toIsometryEquiv.symm) w := rfl
  simp_rw [← around_sum,he,← shifted_total]
  funext x
  rw [total,Fintype.sum_sum_type,Pi.add_apply,Finset.sum_apply]
  conv => lhs; rhs; rw [Fintype.sum_prod_type]
  rfl

def Fits (n s : ℕ) (A : Plane) (p : Weight) :=
  ∃ w, HasRule w ∧ total (rays n s A) w = p

theorem Fits.add (hp : Fits n s A p) (hq : Fits n s A q) : Fits n s A (p+q) := by
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,hv,rfl⟩ := hq
  exact ⟨u+v,hu.add hv,by funext; simp [total,Finset.sum_add_distrib]⟩

theorem Fits.sum {ι : Type*} [Fintype ι] {w : ι → Weight} (h : ∀ i, Fits n s A (w i)) :
    Fits n s A (∑ i,w i) := by
  unfold Fits at h
  choose u hu he using h
  exact ⟨∑ i,u i,HasRule.sum hu,by rw [total_sum]; simp_rw [he]⟩

theorem Fits.orbit (h : Fits n s A (dihedralSum n p)) : OrbitTiling n (rays n s A) p := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw,Filter.EventuallyEq.of_eq he⟩

def face (n : ℕ) (b : Bool) (p : Weight) :=
  if b then rotations n p else rotations n (reflect p)

theorem face_pair (n : ℕ) (b : Bool) (p : Weight) :
    face n b p + face n (!b) p = dihedralSum n p := by
  cases b <;> simp [face,dihedralSum,add_comm]

def side (i : Fin n) (A : Plane) (b : Bool) : Plane :=
  if b then spin i A else spin i (reflectLinear A)

theorem side_flip (i : Fin n) (hA : reflectLinear A = -A) (b : Bool) :
    side i A (!b) = -side i A b := by cases b <;> simp [side,hA]

theorem ray [NeZero n] (hp : HasRule p) (b : Bool) (s : ℕ) (A : Plane) (i : Fin n) :
    Fits n s A (dihedralSum n p +
      ∑ j : Fin s, face n b (shift ((j.val+1 : ℝ) • side i A b) p)) := by
  cases b
  · refine ⟨reflect (turn i p),(hp.turn i).reflect,?_⟩
    rw [ray_total,dihedralSum_reflect,dihedralSum_turn]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [shift_reflect,shift_turn,reflect_turn,rotations_turn]
    rfl
  refine ⟨turn i p,hp.turn i,?_⟩
  rw [ray_total,dihedralSum_turn]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [shift_turn,rotations_turn]
  rfl

end RegularDissection.Tri
