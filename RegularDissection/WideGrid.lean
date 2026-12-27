import RegularDissection.WideColumn

/-! The same coarse grid may be subdivided at any positive real scale.
Its original reflection then continues to exchange the two coordinates. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Grid
open Bands

variable (G : Grid) {n s : ℕ} {A : Plane}

def chart : Chart := ⟨fun z => (G.p z,G.q z),G.first,G.second⟩

theorem along_step : G.chart.step G.u = east := by
  have h := G.chart.sub 0 G.u
  have he : G.chart (0-G.u) = G.chart 0 - east := by
    ext <;> simp only [chart,east,Prod.fst_sub,Prod.snd_sub,sub_zero,(G.along _).1,(G.along _).2]
  exact sub_right_inj.mp (h.symm.trans he)

theorem across_step : G.chart.step G.v = north := by
  have h := G.chart.sub 0 G.v
  have he : G.chart (0-G.v) = G.chart 0 - north := by
    ext <;> simp only [chart,north,Prod.fst_sub,Prod.snd_sub,sub_zero,(G.across _).1,(G.across _).2]
  exact sub_right_inj.mp (h.symm.trans he)

def finer (r : ℝ) {c : ℝ} (hc : 0 < c) : Grid where
  p z := c*(G.p z-r)
  q z := c*(G.q z-r)
  u := c⁻¹ • G.u
  v := c⁻¹ • G.v
  first := (G.first.sub (.const r)).scale c
  second := (G.second.sub (.const r)).scale c
  along z := by
    have h := G.chart.sub z (c⁻¹ • G.u)
    rw [Chart.step_smul,G.along_step] at h
    have hp := congrArg Prod.fst h
    have hq := congrArg Prod.snd h
    simp [chart,east] at hp hq
    rw [hp,hq]
    constructor
    · field_simp; ring
    rfl
  across z := by
    have h := G.chart.sub z (c⁻¹ • G.v)
    rw [Chart.step_smul,G.across_step] at h
    have hp := congrArg Prod.fst h
    have hq := congrArg Prod.snd h
    simp [chart,north] at hp hq
    rw [hp,hq]
    constructor
    · rfl
    field_simp; ring

theorem finer_swaps (i : Fin n) (hs : G.Swaps i) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    (G.finer r hc).Swaps i := by
  intro x
  simp [finer,(hs x).1,(hs x).2]

def box (r w p q : ℝ) := r ≤ p ∧ p < r+w ∧ r ≤ q ∧ q < r+w

theorem fine_box [NeZero n] {N : ℕ} (i : Fin n) (hs : G.Swaps i)
    (ha : reflectLinear A = -A) (hu : Direction n A G.u) (hm : s+2 ∣ N) :
    OrbitTiling n (Tri.rays n s A) (mark (G.half (box 0 N))) := by
  apply G.fold i hs (fun p q => by unfold box; tauto)
  have he : east ∈ G.chart.allowed n A := ⟨_,hu,G.along_step⟩
  have heq : G.chart.piece (zone 0 N ∩ selected_column N) = G.selected (box 0 N) := by
    unfold Chart.piece selected
    congr 1
    ext x
    simp only [mem_preimage,mem_inter_iff,chart,region,zone,selected_column,column,mem_ofPred_eq,
      box,zero_add]
    tauto
  rw [← heq]
  exact (Paved.selected he hm).orbit ha

end RegularDissection.Grid
