import RegularDissection.HookBases
import RegularDissection.HexCounts

noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.Hex

def Copies (k : ℕ) (v : Code → ℕ) :=
  ∃ f : List Move, f.length = k ∧ ∀ c, valid c = true → (placed f hook).count c = v c

def small (c : Code) :=
  (c.1 = 0 ∧ 0 ≤ c.2.1 ∧ c.2.1 < 2) ∨ (c.2.2 = -1 ∧ c.2.1 = -1)

theorem hook_mem {c : Code} (h : valid c = true) : c ∈ hook ↔ small c := by
  obtain ⟨x,y,z⟩ := c
  simp only [valid,decide_eq_true_eq] at h
  simp only [hook,small,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

theorem hook_count {c : Code} (h : valid c = true) : hook.count c = bit (small c) := by
  rw [list_count (by decide : hook.Nodup),hook_mem h]

namespace Copies
variable {k l n : ℕ} {u v : Code → ℕ}

theorem table {f : List Move} (hc : check f hook n = true) :
    Copies f.length (bandCount n) := by
  refine ⟨f,rfl,fun c h => ?_⟩
  rw [(check_perm hc).count_eq,host_count h]

theorem empty : Copies 0 (fun _ => 0) := ⟨[],rfl,fun _ _ => rfl⟩

theorem zero : Copies 0 (bandCount 0) := table (f := []) (by decide +kernel)

theorem single : Copies 1 (fun c => bit (small c)) := by
  refine ⟨[.T 0 0],rfl,fun c h => ?_⟩
  have he : placed [.T 0 0] hook = hook := by decide +kernel
  rw [he,hook_count h]

theorem add (a : Copies k u) (b : Copies l v) : Copies (k+l) (u+v) := by
  obtain ⟨f,hf,h⟩ := a
  obtain ⟨g,hg,j⟩ := b
  refine ⟨f++g,by rw [List.length_append,hf,hg],fun c hc => ?_⟩
  rw [show placed (f++g) hook = placed f hook ++ placed g hook from List.flatMap_append,
    List.count_append,h c hc,j c hc]
  rfl

theorem post (h : Copies k u) (g : Move) (t : Code → Code)
    (hi : ∀ c z, g.index z = c ↔ z = t c) (hv : ∀ c, valid c = true → valid (t c) = true) :
    Copies k (fun c => u (t c)) := by
  obtain ⟨f,hf,h⟩ := h
  refine ⟨f.map (fun j => Move.seq j g),by rw [List.length_map,hf],fun c hc => ?_⟩
  rw [placed_post,count_move (hi c),h _ (hv c hc)]

theorem range {f : ℕ → Code → ℕ} (s : ℕ) (h : ∀ i, Copies 1 (f i)) :
    Copies s (∑ i ∈ Finset.range s, f i) := by
  induction s with
  | zero => rw [Finset.range_zero,Finset.sum_empty]; exact empty
  | succ s ih => rw [Finset.sum_range_succ]; exact ih.add (h s)

theorem lifts (c : Copies k (bandCount n)) (hn : 0 < n) :
    ∃ (G : Grid) (f : List Move) (L : Lattice G), f.length = k ∧
      total (fun i : Fin f.length => (f.get i).iso L) (tiles G hook) =ᶠ[residual Plane]
        mark (OddFour.polygon 6) := by
  obtain ⟨f,hf,h⟩ := c
  obtain ⟨G,⟨L⟩,ht⟩ := coordinates n hn
  refine ⟨G,f,L,hf,?_⟩
  rw [total_placed]
  apply EventuallyEq.trans _ ht
  filter_upwards [regular_points G] with x hx
  rw [read hx,read hx,h _ (picked hx),host_count (picked hx)]

end Copies
end RegularDissection.Hex
