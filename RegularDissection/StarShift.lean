import RegularDissection.StarSeeds
import RegularDissection.StarCuts

noncomputable section
open Set Pentagon
open scoped Classical
namespace RegularDissection.Stars
open Radial
variable {m z : ℤ} {δ η s t : ℝ} {l : ℕ} {G : Grid}

theorem phase_sub (h : -(m:ℝ)*δ = η+z) (G : Grid) (x : Plane) (l : ℕ) (e : Bool) :
    phase G m (x-offset G δ l e) = Int.fract (phase G m x - l*η) := by
  rw [offset_eq,phase,(shifted _ _ _).1,(shifted _ _ _).2,phase,Int.fract_fract_sub]
  rw [show (m:ℝ)*(G.p x-((e.toNat:ℝ)-l*δ)-G.q x) =
      ((m:ℝ)*(G.p x-G.q x)-l*η) - ((m*(e.toNat:ℤ)+(l:ℤ)*z:ℤ):ℝ) by
        push_cast
        linear_combination -(l:ℝ)*h,Int.fract_sub_intCast]

theorem slide_seed (h : -(m:ℝ)*δ = η+z) (G : Grid) (hs : 0 ≤ s)
    (ht : t+l*η ≤ 1) (hv : 0 ≤ (l:ℝ)*η) (hd : 0 ≤ (l:ℝ)*δ) (hd' : (l:ℝ)*δ ≤ 1) :
    slide G δ l (seed G m s t) = seed G m (s+l*η) (t+l*η) := by
  funext x
  have eq (e : Bool) : (s ≤ phase G m (x-offset G δ l e) ∧
      phase G m (x-offset G δ l e) < t) ↔ s+l*η ≤ phase G m x ∧ phase G m x < t+l*η := by
    rw [phase_sub h]
    exact frac_step hs ht hv ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have he (P Q : Prop) [Decidable P] : (if P then bit Q else 0) = bit (P ∧ Q) := by
    by_cases hp : P <;> simp [bit,hp]
  have hm (S : Set Plane) (z : Plane) : mark S z = bit (z ∈ S) := rfl
  simp only [slide,Pi.add_apply,shift,clip,seed,hm,mem_ofPred_eq,eq]
  rw [he,he]
  symm
  apply split_bit <;>
    simp only [unitBox,wrap,offset_eq,(shifted _ _ _).1,(shifted _ _ _).2,
      Bool.toNat_true,Bool.toNat_false,Nat.cast_zero,Nat.cast_one] <;> grind

theorem seed_packs (h : -(m:ℝ)*δ = η+z) (G : Grid)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hη : 1/6 ≤ η) (hη' : η ≤ 1/4) :
    spread G (seed G m 0 (1/2)) =
      pack G δ true (seed G m 0 (1/2-2*η)) + pack G δ false (seed G m (1/2-2*η) η) := by
  have a : 0 ≤ 1/2-2*η := by linarith
  have b : 1/2-2*η ≤ η := by linarith
  have step : slide G δ 1 (seed G m 0 η) = seed G m η (2*η) := by
    have hs := slide_seed h G (s := 0) (t := η) (l := 1) le_rfl
      (by norm_num; linarith) (by norm_num; linarith) (by simpa using hδ) (by norm_num; linarith)
    simpa only [Nat.cast_one,one_mul,zero_add,two_mul] using hs
  have tail : slide G δ 2 (seed G m 0 (1/2-2*η)) = seed G m (2*η) (1/2) := by
    have hs := slide_seed h G (s := 0) (t := 1/2-2*η) (l := 2) le_rfl
      (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    simpa only [Nat.cast_ofNat,zero_add,sub_add_cancel] using hs
  rw [seed_sum G m (by linarith : (0:ℝ) ≤ 2*η) (by linarith : 2*η ≤ 1/2),
    seed_sum G m (by linarith : (0:ℝ) ≤ η) (by linarith : η ≤ 2*η),
    spread_add G _ _,spread_add G _ _,← step,← tail,seed_sum G m a b]
  simp only [pack,ite_true,Bool.false_eq_true,ite_false,add_zero,slide_add G δ 1 _ _,
    spread_add G _ _]
  have join (a b c d e : Weight) : a+b+(c+d)+e = a+c+e+(b+d) := by ac_rfl
  exact join _ _ _ _ _

theorem Axes.half {a : ℕ} [NeZero a] (H : Axes a G δ true) (tables : ShortTables)
    (h : -(m:ℝ)*δ = η+z) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hη : 1/6 ≤ η) (hη' : η ≤ 1/4) : tile a G (spread G (seed G m 0 (1/2))) := by
  rw [seed_packs h G hδ hδ' hη hη']
  exact OrbitTiling.add (H.pack_tile tables hδ (by linarith) (seed_rule _ _ _ _) true)
    (H.pack_tile tables hδ (by linarith) (seed_rule _ _ _ _) false)

end RegularDissection.Stars
