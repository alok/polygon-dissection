import RegularDissection.PhaseEntry28
open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Phase28

variable {α : Type*} {E : Data 1} {i : ℕ} {x : ℂ} {D h L : ℝ}
    {S : Finset α} {event : α → Visit 1} {path : α → Road} {arc : ℂ → ℕ → ℝ}

def entries (S : Finset α) (event : α → Visit 1) (b : Bool) :=
  ((S.filter (fun u => (event u).second=b)).image (fun u => tag (event u))).card

/-- The two entrance counts are counts of classes, not individual lifts. -/
theorem forty_six {T : Data 16} {U : Finset (Visit 16)}
    (g : Visible T x i U arc (0.148*D) (0.315*D))
    (e : Entry E x i S event path arc (1.011*D) (0.315*D)) (hd : 0 < D) :
    U.card + entries S event false + entries S event true ≤ 46 := by
  have bound (b) : entries S event b ≤ 7 := by
    have ht : (entries S event b:ℝ)*(0.315*D) ≤ 2*(1.011*D)+0.315*D :=
      e.classes (by positivity) (by positivity) b
    have h8 : (entries S event b:ℝ) < 8 :=
      (mul_lt_mul_iff_of_pos_right hd).mp (by linarith)
    have h8' : entries S event b < 8 := by exact_mod_cast h8
    omega
  exact Nat.add_le_add (Nat.add_le_add (g.local_double hd) (bound false)) (bound true)

theorem sixty_four {T : Data 32} {U : Finset (Visit 32)}
    (g : Visible T x i U arc (0.080*D) (0.938*h))
    (e : Entry E x i S event path arc (0.09*D) (0.897*h))
    (hd : 0 < D) (hh : 0 < h) (ht : 2400*h ≤ D) (hl : 0.16*D ≤ L*h) :
    (U.card:ℝ) < 64*1.07*L ∧
      (entries S event false:ℝ) + entries S event true < 2*1.26*L := by
  have bound (b) : (entries S event b:ℝ) < 1.26*L := by
    have t : (entries S event b:ℝ)*(0.897*h) ≤ 2*(0.09*D)+0.897*h :=
      e.classes (by positivity) (by positivity) b
    apply (mul_lt_mul_iff_of_pos_right hh).mp
    linarith only [t,ht,hl,hd]
  constructor
  · have hc := g.ratio (C:=1.07) hd hh ht hl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide)
    norm_num at hc ⊢
    exact hc
  · linarith only [bound false,bound true]

end RegularDissection.Frame.Phase28
