import RegularDissection.PhasePhysical28
import RegularDissection.FrameRLine
open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Phase28

variable {N : ℕ} {T : Data N} {i : ℕ} {x : ℂ} {R d : ℝ}

def key (u : Visit N) := (u.slot,u.second)

/-- Input on the occupied blocks. The real coordinate is the signed
    centre-to-endpoint arc lifted around the observed endpoint. Blocks and
    their rounded direction indices are deliberately kept distinct. -/
structure Visible (T : Data N) (x : ℂ) (i : ℕ) (S : Finset (Visit N))
    (arc : ℂ → ℕ → ℝ) (R d : ℝ) : Prop where
  qpos : 0 < T.q
  hit : ∀ u ∈ S, T.physical x i u
  angles : ∀ u ∈ S, ∀ v ∈ S, separated T.a T.g u.H v.H
  near : ∀ u ∈ S, |arc (T.atEnd u) u.block| ≤ R
  gap : ∀ u ∈ S, ∀ v ∈ S,
    T.reference u.block ≡ T.reference v.block [MOD T.q] → u.block ≠ v.block →
    T.atEnd u = T.atEnd v → d ≤ |arc (T.atEnd u) u.block - arc (T.atEnd v) v.block|

namespace Visible
variable {S : Finset (Visit N)} {arc : ℂ → ℕ → ℝ}

theorem per_attempt (h : Visible T x i S arc R d) (hd : 0 < d) (hr : 0 ≤ R)
    (s : Fin N × Bool) :
    ((S.filter (fun u => key u=s)).card:ℝ)*d ≤ 2*R+d := by
  let y := T.finish x i s.1 s.2
  let F := S.filter (fun u => key u=s)
  have info (u) (hu : u ∈ F) :
      u ∈ S ∧ u.slot = s.1 ∧ u.second = s.2 ∧
      T.reference u.block ≡ T.guess i s.1 s.2 [MOD T.q] ∧ |arc y u.block| ≤ R := by
    obtain ⟨hu,hk⟩ := mem_filter.mp hu
    have a : u.slot = s.1 := congrArg Prod.fst hk
    have b : u.second = s.2 := congrArg Prod.snd hk
    have t := (h.hit u hu).read
    refine ⟨hu,a,b,?_,?_⟩
    · rw [← a,← b]
      exact t.layer
    · unfold y
      rw [← a,← b,← t.endpoint]
      exact h.near u hu
  apply line (s:=F) (fun u => arc y u.block) hd (show 0 ≤ 2*R by linarith)
  · intro u hu v hv hne
    obtain ⟨a,b,c,l,_⟩ := info u hu
    obtain ⟨a',b',c',l',_⟩ := info v hv
    have hu' : T.atEnd u = y := by rw [(h.hit u a).read.endpoint,b,c]
    have hv' : T.atEnd v = y := by rw [(h.hit v a').read.endpoint,b',c']
    have hn : u.block ≠ v.block := fun eq => hne (Data.same_phase h.qpos
      (h.angles u a v a') (h.hit u a) (h.hit v a') (b.trans b'.symm) (c.trans c'.symm) eq)
    have d' := h.gap u a v a' (l.trans l'.symm) hn (hu'.trans hv'.symm)
    rwa [hu',hv'] at d'
  · intro u hu v hv
    have h₁ := (abs_le.mp (info u hu).2.2.2.2).2
    have h₂ := (abs_le.mp (info v hv).2.2.2.2).1
    linarith only [h₁,h₂]

/-- Count two possible readings per slot, regardless of fold length.
    Each attempt pays for the actual number of blocks visible in one layer. -/
theorem count (h : Visible T x i S arc R d) (hd : 0 < d) (hr : 0 ≤ R)
    {K : ℕ} (hk : 2*R < K*d) : S.card ≤ 2*N*K := by
  have cap (s : Fin N × Bool) : (S.filter (fun u => key u=s)).card ≤ K := by
    have ht : ((S.filter (fun u => key u=s)).card:ℝ) < (K:ℝ)+1 :=
      (mul_lt_mul_iff_of_pos_right hd).mp (by linarith only [h.per_attempt hd hr s,hk])
    have hs : (S.filter (fun u => key u=s)).card < K+1 := by exact_mod_cast ht
    exact Nat.le_of_lt_succ hs
  calc
    _ = ∑ s : Fin N × Bool, (S.filter (fun u => key u=s)).card := by
      simpa using (sum_fiberwise S (key (N:=N)) (fun _ => (1:ℕ))).symm
    _ ≤ ∑ _s : Fin N × Bool, K := sum_le_sum fun s _ => cap s
    _ = _ := by simp [Fintype.card_prod,Nat.mul_comm]

theorem local_double {T : Data 16} {S : Finset (Visit 16)} {D : ℝ}
    (h : Visible T x i S arc (0.148*D) (0.315*D)) (hd : 0 < D) : S.card ≤ 32 := by
  exact h.count (K:=1) (by linarith) (by linarith) (by norm_num; linarith)

theorem double {T : Data 16} {E : Data 1} {D : ℝ}
    {S : Finset (Visit 16)} {U : Finset (Visit 1)}
    (h : Visible T x i S arc (0.148*D) (0.315*D))
    (e : Visible E x i U arc (1.011*D) (0.315*D)) (hd : 0 < D) :
    S.card + U.card ≤ 46 := by
  have g : U.card ≤ 14 := e.count (K:=7) (by linarith) (by linarith) (by norm_num; linarith)
  exact Nat.add_le_add (h.local_double hd) g

theorem single {T : Data 32} {S : Finset (Visit 32)}
    (h : Visible T x i S arc R d) (hd : 0 < d) (hr : 0 ≤ R)
    {K : ℕ} (hk : 2*R < K*d) : S.card ≤ 64*K := h.count hd hr hk

end Visible
end RegularDissection.Frame.Phase28
