import RegularDissection.PairFlat

/-! A finite certificate for a whole polygonal prototype. A displacement may
be oblique in the coordinates of the circumcircle. Flat triangles appear
only in the boundary computation, never in the prototype. -/
noncomputable section
open Pentagon Filter Finset
open OddFour (root polygon)
namespace RegularDissection.Euler396
open Seven Glide Unified

structure Placement where
  code : Seed → Seed
  angle : ℕ
  flip : Bool
  offset : Seed

def movedEdges (m : Placement) (Q : List Tr) : List Seg :=
  let L := Q.flatMap (triangle (base ∘ m.code))
  if m.flip then L.map Prod.swap else L

def valid (r : ℂ) (m : Placement) := ∀ x,
  pt r (m.code x) = act r m.angle m.flip 0 (pt r x) + pt r m.offset

def iso (r : Circle) (m : Placement) : Motion :=
  Batch.rigid 1 0 (pt r m.offset) * motion r m.angle m.flip 0

variable {r : Circle} {Q Z : List Tr} {M : List Placement} {k n : ℕ}

theorem val_base (r : ℂ) (x : Seed) : val r (base x) = pt r x := by
  simp [base,Seven.val,pt]

theorem placed (h : positive r Q) (m : Placement) (hm : valid r m) :
    ∀ᶠ p in residual Plane,
      trace r (crossing (complexToPlane.symm p)) (movedEdges m Q) =
      2 * (mass r Q ((iso r m).symm p):ℤ) := by
  let F (z : ℂ) := act r m.angle m.flip 0 z + pt r m.offset
  have hf (x : Seed) : id (val r ((base ∘ m.code) x)) = F (pt r x) := by
    rw [id_eq,Function.comp_apply,val_base]
    exact hm x
  have hg (z : ℂ) : iso r m (complexToPlane z) = complexToPlane (F z) := by
    rw [iso,IsometryEquiv.mul_apply,motion_eq,Batch.rigid_apply,Circle.coe_one,sub_zero,one_mul]
  have hs : SideMap F (sigma m.flip) := by
    intro a b c
    simpa only [F,side,add_sub_add_right_eq_sub] using act_side r m.angle m.flip 0 a b c
  have hu : sigma m.flip ≠ 0 := by cases m.flip <;> norm_num [sigma]
  filter_upwards [Seven.moved h hf hg hs hu] with p hp
  change trace r (crossing (complexToPlane.symm p)) (Q.flatMap (triangle (base ∘ m.code))) =
    sign (sigma m.flip) * (2 * (mass r Q ((iso r m).symm p):ℤ)) at hp
  unfold movedEdges
  cases he : m.flip <;> norm_num [read_flip (crossing_reverse _),hp,he,sigma,sign]

theorem copies_count (h : positive r Q) (hm : ∀ m ∈ M, valid r m) :
    ∀ᶠ p in residual Plane, trace r (crossing (complexToPlane.symm p))
      (M.flatMap (fun m => movedEdges m Q)) =
      2 * (total (fun i : Fin M.length => iso r (M.get i)) (mass r Q) p:ℤ) := by
  induction M with
  | nil => simp [trace,total]
  | cons m l ih =>
    filter_upwards [placed h m (hm m List.mem_cons_self),
      ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))] with p hp hl
    rw [List.flatMap_cons,trace_append,hp,hl]
    simp [total,Fin.sum_univ_succ]
    ring

def border (n : ℕ) (v : ℕ → Seed) : List Seg :=
  (List.range n).map fun i => (base (v (i+1)),base (v i))

theorem border_eq (r : ℂ) (n k : ℕ) (v : ℕ → Seed)
    (hv : ∀ i, pt r (v i) = r^i * (k:ℂ)) (E : ℂ → ℂ → ℤ) :
    trace r E (border n v) = outline r n k E := by
  unfold border outline
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    rw [List.range_succ,List.map_append,trace_append,ih,sum_range_succ]
    simp [trace,Seven.read,val_base,hv,power_turn]

def balanced (L : List Seg) : Bool :=
  decide (Whole.arrange 6 L = Whole.arrange 6 (L.map Prod.swap))

theorem balanced_zero {L : List Seg} (hc : balanced L = true) (r z : ℂ) :
    trace r (crossing z) L = 0 := by
  rw [balanced,decide_eq_true_eq] at hc
  have he := congrArg (trace r (crossing z)) hc
  rw [Whole.arranged,Whole.arranged,read_flip (crossing_reverse z)] at he
  omega

def chain (Q : List Tr) (M : List Placement) (n : ℕ) (v : ℕ → Seed) (Z : List Tr) :=
  M.flatMap (fun m => movedEdges m Q) ++ border n v ++ Z.flatMap (triangle base)

theorem dissection (hn : 3 ≤ n) (hk : 0 < k) (hr : (r:ℂ) = root n)
    (h : positive r Q) (hne : Q ≠ []) (hm : ∀ m ∈ M, valid r m)
    (v : ℕ → Seed) (hv : ∀ i, pt r (v i) = (r:ℂ)^i * (k:ℂ))
    (hz : ∀ x ∈ Z, Whole.signed r x = 0) (hc : balanced (chain Q M n v Z) = true) :
    Dissects (polygon n) (Seven.prototype r Q k hk)
      (fun i : Fin M.length => normalized (s := (k:ℝ)) (by positivity) (iso r (M.get i))) := by
  apply scaled_support hn (by positivity) (solid h hne) (support r Q)
  filter_upwards [copies_count h hm,frame_index hn hk] with p hp he
  have ho := balanced_zero hc r (complexToPlane.symm p)
  rw [chain,trace_append,Whole.lines_zero (crossing_along _) (crossing_reverse _) hz,
    trace_append,hp,border_eq _ _ _ v hv] at ho
  rw [← hr] at he
  omega

end RegularDissection.Euler396
