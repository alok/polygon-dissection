import RegularDissection.HexTable

/-! Discrete counts on arbitrary lists, with repetitions allowed.
Indices of sum -1 or -2 suffice because the geometric test set lies
strictly inside the three strips. -/
noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.Hex

def inBand (n : ℕ) (c : Code) :=
  (-(n:ℤ) ≤ c.1 ∧ c.1 < n) ∧ (-(n:ℤ) ≤ c.2.1 ∧ c.2.1 < n) ∧
      (-(n:ℤ) ≤ c.2.2 ∧ c.2.2 < n)

def bandCount (n : ℕ) (c : Code) := bit (inBand n c)

theorem picked {G : Grid} {x : Plane} (hx : regular (coords G x)) :
    valid (pick (coords G x)) = true := by
  obtain ⟨h₁,h₂,h₃⟩ := (owns_iff hx (pick (coords G x))).mpr rfl
  simp only [strip,pick,coords] at h₁ h₂ h₃
  have hlo : (-3:ℝ) < ↑⌊G.p x⌋ + ↑⌊G.q x-G.p x⌋ + ↑⌊-G.q x⌋ := by linarith
  have hhi : (↑⌊G.p x⌋:ℝ) + ↑⌊G.q x-G.p x⌋ + ↑⌊-G.q x⌋ < 0 := by linarith
  norm_cast at hlo hhi
  unfold valid
  apply decide_eq_true
  simp only [pick,coords]
  omega

theorem list_count {s : List Code} (hs : s.Nodup) (c : Code) :
    s.count c = bit (c ∈ s) := by
  by_cases h : c ∈ s
  · rw [List.count_eq_one_of_mem hs h]
    simp [bit,h]
  simp [List.count_eq_zero_of_not_mem h,bit,h]

theorem host_count {c : Code} (hc : valid c = true) (n : ℕ) :
    (host n).count c = bandCount n c := by
  rw [list_count (host_nodup n),bandCount]
  apply congrArg bit
  apply propext
  rw [host_mem,inBand]
  simp only [valid,decide_eq_true_eq] at hc
  tauto

theorem read {G : Grid} {x : Plane} (hx : regular (coords G x)) (s : List Code) :
    tiles G s x = s.count (pick (coords G x)) := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    have h : seed G c x = if c = pick (coords G x) then 1 else 0 := by
      rw [seed,mark_apply]
      apply if_congr _ rfl rfl
      exact owns_iff hx _
    rw [tiles,List.map_cons,List.sum_cons,Pi.add_apply,h,← show tiles G s =
      (s.map (seed G)).sum from rfl,ih,List.count_cons,add_comm]
    simp

theorem count_move {g : Move} {c d : Code}
    (he : ∀ z, g.index z = c ↔ z = d) (s : List Code) :
    (s.map g.index).count c = s.count d := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,ih]
    simp [he]

theorem placed_post (f : List Move) (g : Move) (s : List Code) :
    placed (f.map (fun h => Move.seq h g)) s = (placed f s).map g.index := by
  induction f with
  | nil => rfl
  | cons h f ih =>
    simp only [placed,List.map_cons,List.flatMap_cons,List.map_append,List.map_map] at ih ⊢
    rw [ih]; rfl

end RegularDissection.Hex
