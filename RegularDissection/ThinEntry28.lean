import RegularDissection.StripWalk28
import RegularDissection.MillionCost28
open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Phase28
variable {D : ℝ} {α : Type*} {S A : Finset α} {E : Data 1}
    {event : α → Visit 1} {path : α → Road} {arc : ℂ → ℕ → ℝ}
    {x : ℂ} {i : ℕ} {N : ℕ} {T : Data N} {U : Finset (Visit N)}

/-- The vertical coordinate of the actual entrance endpoint in its
block frame, with only a coarse change of coordinates back to the arc.
No estimate on the intermediate heights is part of the assumptions. -/
def Tracks (E : Data 1) (A : Finset α) (event : α → Visit 1) (path : α → Road)
    (arc : ℂ → ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ u ∈ A, ∃ (F c X : ℝ) (P : Walk28 F c) (k : ℕ),
    0 < F ∧ F ≤ 0.096*D ∧ k ≤ P.len ∧ |(P.pt X 0).2-c| ≤ 0.160*D ∧
    |arc ((withRoad E (path u)).atEnd (event u)) (event u).block| ≤
      1.9*|(P.pt X k).2-c| + 0.010*D

theorem restrict_entry (e : Entry E x i S event path arc (1.011*D) (0.315*D))
    (sub : A ⊆ S) (walk : Tracks E A event path arc D) :
    Entry E x i A event path arc (0.314*D) (0.315*D) := by
  refine ⟨e.qpos,fun u hu => e.hit u (sub hu),fun u hu => e.common u (sub hu),
    fun u hu v hv => e.angles u (sub hu) v (sub hv),?_,
    fun u hu v hv => e.gap u (sub hu) v (sub hv)⟩
  intro u hu
  obtain ⟨F,c,X,P,k,hf,hf',hk,hs,ha⟩ := walk u hu
  obtain ⟨lo,hi⟩ := P.hull (A:=X) hf hk
  rw [abs_le] at hs
  have low : c-0.160*D ≤ (P.pt X k).2 :=
    le_trans (le_min (by linarith) (by linarith)) lo
  have high : (P.pt X k).2 ≤ c+0.160*D :=
    le_trans hi (max_le (by linarith) (by linarith))
  have h : |(P.pt X k).2-c| ≤ 0.160*D := abs_le.mpr (by constructor <;> linarith)
  linarith only [h,ha]

theorem entrance_bound {R d : ℝ} {K : ℕ} (e : Entry E x i S event path arc R d)
    (hr : 0 ≤ R) (hd : 0 < d) (hk : 2*R < K*d) (b : Bool) :
    entries S event b ≤ K := by
  have ht : (entries S event b:ℝ)*d ≤ 2*R+d := e.classes hr hd b
  have hs : (entries S event b:ℝ) < (K:ℝ)+1 :=
    (mul_lt_mul_iff_of_pos_right hd).mp (by linarith)
  have he : entries S event b < K+1 := by exact_mod_cast hs
  omega

def visits (U : Finset (Visit N)) (S : Finset α) (event : α → Visit 1) :=
  U.card + entries S event false + entries S event true

/-- Same principal movements, same distribution. Only the set of
entrance events eligible for the first summand is restricted. -/
theorem two_supports (arg : ℂ → ℝ) (L : Layout T U 7 2)
    (ha : deviations T U (physicalAngle arg T x i) 0.36 0.78 0.227 0.229 0.016)
    (g : Visible T x i U arc (0.149*D) (0.315*D))
    (e : Entry E x i S event path arc (1.011*D) (0.315*D)) (hd : 0 < D)
    (sub : A ⊆ S) (walk : Tracks E A event path arc D) :
    visits U A event ≤ 22 ∧ visits U S event ≤ 32 := by
  have loc : U.card ≤ 18 :=
    along_axis L (by norm_num) (by norm_num) ha.fits g (by positivity) (by positivity)
      (K:=1) (by norm_num; linarith)
  have s (b) : entries S event b ≤ 7 :=
    entrance_bound e (by positivity) (by positivity) (by norm_num; linarith) b
  have a (b) : entries A event b ≤ 2 :=
    entrance_bound (restrict_entry e sub walk) (by positivity) (by positivity)
      (by norm_num; linarith) b
  exact ⟨Nat.add_le_add (Nat.add_le_add loc (a false)) (a true),
    Nat.add_le_add (Nat.add_le_add loc (s false)) (s true)⟩

end RegularDissection.Frame.Phase28
