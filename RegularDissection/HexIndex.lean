import RegularDissection.HexEven
import RegularDissection.CommonMotions

/-! An open triangle of the equilateral lattice is encoded by three
consecutive-integer strips.  There is no orientation flag to track:
the sum of its three indices is either -1 or -2. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Hex
open MirrorRows
abbrev Code := ℤ × ℤ × ℤ
abbrev XYZ := ℝ × ℝ × ℝ

def coords (G : Grid) (x : Plane) : XYZ := (G.p x,G.q x-G.p x,-G.q x)

def strip (i : ℤ) (x : ℝ) := (i:ℝ) < x ∧ x < i+1

def owns (c : Code) (p : XYZ) :=
  strip c.1 p.1 ∧ strip c.2.1 p.2.1 ∧ strip c.2.2 p.2.2

def seed (G : Grid) (c : Code) := mark {x | owns c (coords G x)}

def tiles (G : Grid) (L : List Code) := (L.map (seed G)).sum

def axis (n : ℕ) := (List.range (2*n)).map (fun j : ℕ => (j:ℤ)-n)

def valid (c : Code) := decide (-2 ≤ c.1+c.2.1+c.2.2 ∧ c.1+c.2.1+c.2.2 ≤ -1)

def host (n : ℕ) := (axis n ×ˢ (axis n ×ˢ axis n)).filter valid

theorem axis_nodup (n : ℕ) : (axis n).Nodup := by
  unfold axis
  apply List.Nodup.map _ List.nodup_range
  intro i j h
  change (i:ℤ)-n = (j:ℤ)-n at h
  omega

theorem host_nodup (n : ℕ) : (host n).Nodup :=
  ((axis_nodup n).product ((axis_nodup n).product (axis_nodup n))).filter _

theorem axis_mem {n : ℕ} {i : ℤ} : i ∈ axis n ↔ -(n:ℤ) ≤ i ∧ i < n := by
  simp only [axis,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,h,rfl⟩; omega
  exact fun _ => ⟨(i+n).toNat,by omega,by omega⟩

theorem host_mem {n : ℕ} {c : Code} : c ∈ host n ↔
    (-(n:ℤ) ≤ c.1 ∧ c.1 < n) ∧ (-(n:ℤ) ≤ c.2.1 ∧ c.2.1 < n) ∧
    (-(n:ℤ) ≤ c.2.2 ∧ c.2.2 < n) ∧ (-2 ≤ c.1+c.2.1+c.2.2 ∧ c.1+c.2.1+c.2.2 ≤ -1) := by
  obtain ⟨i,j,k⟩ := c
  simp only [host,List.mem_filter,List.mem_product,axis_mem,valid,decide_eq_true_eq]
  tauto

theorem strip_rule {f : Plane → ℝ} (hf : Coordinate f) (i : ℤ) :
    OddFour.Rule fun z => strip i (f (complexToPlane z)) :=
  ((Coordinate.const _).lt hf).both (hf.lt (Coordinate.const _))

theorem seed_rule (G : Grid) (c : Code) : HasRule (seed G c) := by
  have hn : Coordinate (fun x => -G.q x) := by
    simpa only [zero_sub] using (Coordinate.const 0).sub G.second
  exact HasRule.mark ((strip_rule G.first c.1).both
    ((strip_rule (G.second.sub G.first) c.2.1).both (strip_rule hn c.2.2)))

theorem tiles_rule (G : Grid) (L : List Code) : HasRule (tiles G L) := by
  induction L with
  | nil =>
    rw [tiles,List.map_nil,List.sum_nil]
    change OddFour.Rule (fun _ => 0 < (0:ℕ))
    exact ((Coordinate.const 0).lt (Coordinate.const 0)).congr (by simp)
  | cons c L ih =>
    rw [tiles,List.map_cons,List.sum_cons]
    exact (seed_rule G _).add ih

end RegularDissection.Hex
