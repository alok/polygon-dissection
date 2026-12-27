import RegularDissection.StarTable

noncomputable section
open Pentagon
namespace RegularDissection.Stars
open Radial Residues

variable {a : ℕ} [NeZero a] {G : Grid} {δ : ℝ} {p : Weight} {b : Bool}

def tile (a : ℕ) (G : Grid) (p : Weight) :=
  OrbitTiling (a*3) (motions a (@around (a*3)) (fun _ : Unit => G.u)) p

def pos (G : Grid) (δ : ℝ) (x : Site) :=
  x.1 • G.u + x.2.1 • G.v + x.2.2 • ((-δ) • G.u)

def weights (G : Grid) (δ : ℝ) (p : Weight) (s : List Site) :=
  (s.map fun x => shift (pos G δ x) p).sum

structure Axes (a : ℕ) [NeZero a] (G : Grid) (δ : ℝ) (b : Bool) : Prop where
  even : Even a
  self : direction a G.u (0 : Fin 3) G.u
  next : direction a G.u (1 : Fin 3) G.v
  reflected : direction a G.u (1 : Fin 3) (reflectLinear G.u)
  third : direction a G.u (2 : Fin 3) ((2-δ) • G.u - G.v)
  base : b = false → δ = 1

theorem Axes.forward_step (H : Axes a G δ b) {x y : Site} {k : Fin 3}
    (h : forward b x y k = true) : direction a G.u k (pos G δ y - pos G δ x) := by
  fin_cases k
  · have hy : y = (x.1+1,x.2.1,x.2.2) := by simpa [forward] using h
    rw [hy,show pos G δ (x.1+1,x.2.1,x.2.2) - pos G δ x = G.u by
      simp only [pos,add_smul,one_smul]; abel]
    exact H.self
  · have hy : y = (x.1,x.2.1+1,x.2.2) := by simpa [forward] using h
    rw [hy,show pos G δ (x.1,x.2.1+1,x.2.2) - pos G δ x = G.v by
      simp only [pos,add_smul,one_smul]; abel]
    exact H.next
  · have hy : y.1 = x.1+(1+b.toNat) ∧ y.2.1+1 = x.2.1 ∧ y.2.2 = x.2.2+b.toNat := by
      simpa [forward] using h
    have he : pos G δ y - pos G δ x = (2-δ) • G.u - G.v := by
      simp only [pos,hy.1,← hy.2.1,hy.2.2,add_smul,one_smul,sub_smul,two_smul,neg_smul]
      cases b
      · rw [H.base rfl]
        simp only [Bool.toNat_false,zero_smul,one_smul]
        abel
      · simp only [Bool.toNat_true,one_smul]
        abel
    rw [he]
    exact H.third

theorem Axes.step (H : Axes a G δ b) {x y : Site} {k : Fin 3}
    (h : edge b x y k = true) : direction a G.u k (pos G δ y - pos G δ x) := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact H.forward_step h
  rw [← neg_sub (pos G δ x)]
  exact (H.forward_step h).neg H.even

theorem Axes.star (H : Axes a G δ b) (hp : HasRule p)
    {s : Star} (h : s.good b = true) : tile a G (weights G δ p s.sites) := by
  simp only [Star.good,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi,hj⟩,hk⟩,hc⟩ := h
  have ht := four H.reflected one_ne_zero (H.step hi) (H.step hj) (H.step hk) hc hp
  simpa only [tile,weights,Star.sites,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,add_assoc] using ht

theorem weights_append (G : Grid) (δ : ℝ) (p : Weight) (s t : List Site) :
    weights G δ p (s++t) = weights G δ p s + weights G δ p t := by simp [weights]

theorem partition (G : Grid) (δ : ℝ) (p : Weight) (f : Site → Bool) (L : List Site) :
    weights G δ p (L.filter f) + weights G δ p (L.filter (fun x => !f x)) =
      weights G δ p L := by
  induction L with
  | nil => simp [weights]
  | cons x l ih =>
    unfold weights at ih ⊢
    cases hf : f x <;> simp [hf] <;> rw [← ih] <;> abel

theorem arranged (G : Grid) (δ : ℝ) (p : Weight) (n : ℕ) (L : List Site) :
    weights G δ p (arrange n L) = weights G δ p L := by
  induction n generalizing L with
  | zero =>
    rw [arrange]
    exact ((List.perm_insertionSort (fun x y => rank x ≤ rank y) L).map
      (fun x => shift (pos G δ x) p)).sum_eq
  | succ j ih => rw [arrange,weights_append,ih,ih,partition]

theorem empty (a : ℕ) (G : Grid) : tile a G 0 :=
  ⟨0,OddFour.Rule.const (0 < (0 : ℕ)),Filter.EventuallyEq.of_eq (by
    funext x; simp [total,dihedralSum,rotations,reflect])⟩

theorem Axes.table (H : Axes a G δ b) (hp : HasRule p)
    {L : List Tag} (h : certified b L) : tile a G (weights G δ p (target L)) := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨hs,he⟩ := Bool.and_eq_true_iff.mp hT
  have heq := congrArg (weights G δ p) (of_decide_eq_true he)
  rw [arranged,arranged] at heq
  rw [← heq]
  clear heq he hT
  induction T with
  | nil => exact empty _ _
  | cons s t ih =>
    obtain ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp hs
    rw [List.flatMap_cons,weights_append]
    exact OrbitTiling.add (H.star hp hg) (ih ht)

end RegularDissection.Stars
