import RegularDissection.Placements
import RegularDissection.SevenCount

/-! Whole-piece placements may vary in number, sense and order.
Rotation by s sectors is repeated d times. -/
noncomputable section
open Set Filter Pentagon Finset
open OddFour (root polygon)
open scoped ComplexConjugate Classical
namespace RegularDissection.Whole
open Seven Glide Unified

def Fits (r : ℂ) (m : Placement) :=
  ∀ x, val r (m.code x) = act r m.turn m.mirrored m.shift (pt r x)

def place (r : Circle) (i : ℕ) (m : Placement) :=
  motion r (i+m.turn) m.mirrored m.shift

def family (r : Circle) (s d : ℕ) (M : List Placement) (i : Fin d × Fin M.length) :=
  place r (s*i.1.val) (M.get i.2)

def rotate (r : ℂ) (s j : ℕ) (z : ℂ) := (r^s)^j * z
def roll (r : ℂ) (s d : ℕ) (E : ℂ → ℂ → ℤ) (z w : ℂ) :=
  ∑ j ∈ range d, E (rotate r s j z) (rotate r s j w)

variable {r : Circle} {Q : List Tr} {M : List Placement} {s d k n : ℕ}

theorem single (h : positive r Q) (s j : ℕ) (m : Placement) (hm : Fits r m) :
    ∀ᶠ p in residual Plane,
    trace r (pull (rotate r s j) (crossing (complexToPlane.symm p))) (edges m Q) =
      2 * (mass r Q ((place r (s*j) m).symm p):ℤ) := by
  obtain ⟨f,k,e,u⟩ := m
  change ∀ x, val r (f x) = act r k e u (pt r x) at hm
  have hf (x : Seed) : rotate r s j (val r (f x)) = act r (s*j+k) e u (pt r x) := by
    rw [hm,rotate,act,act,pow_add,← pow_mul,mul_assoc]
  filter_upwards [moved h hf (motion_eq r (s*j+k) e u)
    (act_side r (s*j+k) e u) (by cases e <;> norm_num [sigma])] with p hp
  have he (a b : ℂ) : pull (rotate r s j) (crossing (complexToPlane.symm p)) a b =
      -pull (rotate r s j) (crossing (complexToPlane.symm p)) b a := crossing_reverse _ _ _
  cases e <;> norm_num [edges,place,read_flip he,hp,sign,sigma]

theorem row_sum (h : positive r Q) (s j : ℕ) (hm : ∀ m ∈ M, Fits r m) :
    ∀ᶠ p in residual Plane,
    trace r (pull (rotate r s j) (crossing (complexToPlane.symm p))) (table M Q) =
      2 * (total (fun i : Fin M.length => place r (s*j) (M.get i)) (mass r Q) p:ℤ) := by
  induction M with
  | nil => simp [table,trace,total]
  | cons m l ih =>
    filter_upwards [single h s j m (hm m List.mem_cons_self),
      ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))] with p hp hl
    rw [show table (m::l) Q = edges m Q ++ table l Q by rfl,trace_append,hp,hl]
    simp [total,Fin.sum_univ_succ]
    ring

theorem roll_trace (r : ℂ) (s d : ℕ) (E : ℂ → ℂ → ℤ) (L : List Seg) :
    trace r (roll r s d E) L = ∑ j ∈ range d, trace r (pull (rotate r s j) E) L := by
  induction L with
  | nil => simp [trace]
  | cons a l ih =>
    simp only [trace,List.map_cons,List.sum_cons,sum_add_distrib]
    unfold trace at ih
    rw [ih]
    rfl

theorem count (h : positive r Q) (s d : ℕ) (hm : ∀ m ∈ M, Fits r m) :
    ∀ᶠ p in residual Plane,
    trace r (roll r s d (crossing (complexToPlane.symm p))) (table M Q) =
      2 * (total (family r s d M) (mass r Q) p:ℤ) := by
  have e : ∀ᶠ p in residual Plane, ∀ j : Fin d,
      trace r (pull (rotate r s j.val) (crossing (complexToPlane.symm p))) (table M Q) =
        2*(total (fun i : Fin M.length => place r (s*j.val) (M.get i)) (mass r Q) p:ℤ) :=
    eventually_all.mpr fun j => row_sum h s j.val hm
  filter_upwards [e] with p hp
  rw [roll_trace,← Fin.sum_univ_eq_sum_range (fun j =>
    trace r (pull (rotate r s j) (crossing (complexToPlane.symm p))) (table M Q))]
  rw [total,Fintype.sum_prod_type,Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun j _ => hp j

/-- The exterior may be represented by any list of reversed segments.
Only the scalar crossing identity for that list is needed. -/
theorem dissect (hn : 3 ≤ n) (hk : 0 < k) (hr : (r:ℂ) = root n)
    (h : positive r Q) (hm : ∀ m ∈ M, Fits r m)
    (B : List Seg) (hb : ∀ E, trace r (roll r s d E) B = outline r n k E)
    (hc : ∀ z, trace r (roll r s d (crossing z)) (table M Q ++ B) = 0) :
    Dissects (polygon n) (Seven.prototype r Q k hk)
      (fun i => normalized (s := (k:ℝ)) (by positivity) (family r s d M i)) := by
  have eq : total (family r s d M) (mass r Q) =ᶠ[residual Plane] mark (enlarged n k) := by
    filter_upwards [count h s d hm,frame_index hn hk] with p hp he
    have hz := hc (complexToPlane.symm p)
    rw [trace_append,hp,hb] at hz
    rw [← hr] at he
    omega
  have hne : Q ≠ [] := by
    rintro rfl
    have hs : (k:ℝ) ≠ 0 := by positivity
    have hd := residual_scale
      (p := fun x => total (family r s d M) (mass r []) x = mark (enlarged n k) x) hs eq
    obtain ⟨U,ho,hu,hU⟩ := eventually_residual.mp hd
    obtain ⟨x,hx,hi⟩ := hu.exists_mem_open isOpen_interior (OddFour.polygon_interior_nonempty hn)
    have hz := hU x hx
    have hx' : (k:ℝ) • x ∈ enlarged n k := by
      change (k:ℝ)⁻¹ • (k:ℝ) • x ∈ polygon n
      rw [inv_smul_smul₀ hs]
      exact interior_subset hi
    simp [total,mass,mark_apply,hx'] at hz
  exact scaled_support hn (by positivity) (solid h hne) (support r Q) eq

end RegularDissection.Whole
