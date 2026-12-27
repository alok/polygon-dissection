import RegularDissection.HexIndex

noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.Hex
open MirrorRows

def pick (p : XYZ) : Code := (⌊p.1⌋,⌊p.2.1⌋,⌊p.2.2⌋)
def ordinary (x : ℝ) := ∀ i : ℤ, x ≠ i
def regular (p : XYZ) := ordinary p.1 ∧ ordinary p.2.1 ∧ ordinary p.2.2

theorem avoid {p : Plane → ℝ} (h : Coordinate p) (e : ∃ x y, p x ≠ p y) :
    ∀ᶠ x in residual Plane, ordinary (p x) :=
  eventually_countable_forall.mpr fun i => h.avoid e i

theorem regular_points (G : Grid) : ∀ᶠ x in residual Plane, regular (coords G x) := by
  have hp := avoid G.first ⟨0,0-G.u,by rw [(G.along _).1]; linarith⟩
  have hq := avoid (G.second.sub G.first) ⟨0,0-G.u,by
    rw [(G.along _).1,(G.along _).2]; linarith⟩
  have hn : Coordinate (fun x => -G.q x) := by
    simpa only [zero_sub] using (Coordinate.const 0).sub G.second
  exact hp.and (hq.and (avoid hn ⟨0,0-G.v,by simp only [coords,(G.across _).2]; linarith⟩))

theorem strip_iff {x : ℝ} (h : ordinary x) (i : ℤ) : strip i x ↔ i = ⌊x⌋ := by
  rw [eq_comm,Int.floor_eq_iff]
  exact and_congr_left' (lt_iff_le_and_ne.trans (and_iff_left (Ne.symm (h i))))

theorem owns_iff {p : XYZ} (h : regular p) (c : Code) : owns c p ↔ c = pick p := by
  rw [owns,strip_iff h.1,strip_iff h.2.1,strip_iff h.2.2]
  simp [pick,Prod.ext_iff]

theorem eval {G : Grid} {x : Plane} (hx : regular (coords G x)) (s : List Code) (hs : s.Nodup) :
    tiles G s x = if pick (coords G x) ∈ s then 1 else 0 := by
  induction s with
  | nil => simp [tiles]
  | cons c s ih =>
    obtain ⟨he,hd⟩ := List.nodup_cons.mp hs
    have hc : seed G c x = if c = pick (coords G x) then 1 else 0 := by
      rw [seed,mark_apply]
      apply if_congr _ rfl rfl
      exact owns_iff hx _
    rw [tiles,List.map_cons,List.sum_cons,Pi.add_apply,hc]
    rw [show (s.map (seed G)).sum x = _ from ih hd]
    split_ifs <;> simp_all

theorem bounds {x : ℝ} (h : ordinary x) (n : ℕ) :
    (-(n:ℤ) ≤ ⌊x⌋ ∧ ⌊x⌋ < n) ↔ -(n:ℝ) ≤ x ∧ x ≤ n := by
  rw [Int.le_floor,Int.floor_lt,Int.cast_neg,Int.cast_natCast]
  exact and_congr_right' (lt_iff_le_and_ne.trans
    (and_iff_left (by simpa only [Int.cast_natCast] using h (n:ℤ))))

theorem index_in_host (G : Grid) (n : ℕ) {x : Plane} (hx : regular (coords G x)) :
    pick (coords G x) ∈ host n ↔ zone (-(n:ℝ)) n n (G.p x) (G.q x) := by
  have hb (t : ℝ) (ht : ordinary t) := (strip_iff ht ⌊t⌋).mpr rfl
  obtain ⟨a,b,c⟩ := hx
  have ha := hb _ a
  have hd := hb _ b
  have he := hb _ c
  rw [host_mem,pick,bounds a,bounds b,bounds c]
  have hlim : -2 ≤ ⌊G.p x⌋ + ⌊G.q x-G.p x⌋ + ⌊-G.q x⌋ ∧
      ⌊G.p x⌋ + ⌊G.q x-G.p x⌋ + ⌊-G.q x⌋ ≤ -1 := by
    simp only [coords,strip] at ha hd he
    have hlo : (-3:ℝ) < ↑⌊G.p x⌋ + ↑⌊G.q x-G.p x⌋ + ↑⌊-G.q x⌋ := by linarith
    have hhi : (↑⌊G.p x⌋:ℝ) + ↑⌊G.q x-G.p x⌋ + ↑⌊-G.q x⌋ < 0 := by linarith
    norm_cast at hlo hhi
    omega
  simp only [coords,zone]
  grind

theorem host_total (G : Grid) (n : ℕ) :
    tiles G (host n) =ᶠ[residual Plane] mark (G.region (zone (-(n:ℝ)) n n)) := by
  filter_upwards [regular_points G] with x hx
  rw [eval hx _ (host_nodup n),mark_apply]
  apply if_congr _ rfl rfl
  exact index_in_host G n hx

end RegularDissection.Hex
