import RegularDissection.DirectRing28
open Metric
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram

/-- Compactness is used only in displacement space. Each candidate is
legal for *all* starts selected by the actual final disk. Consequently a
nearest candidate can be selected by a finite Voronoi partition. -/
theorem finite_words (G : Diagram) (fine : G.err ≤ G.s/104) (n : ℕ)
    {W : Set ℂ} (compact : IsCompact W) (init : ∀ u ∈ W, G.Initial u) :
    ∃ F : Finset (Script × ℂ),
      (∀ w ∈ F, w.1.size+1=2^(n+1) ∧ G.Usable w.1 w.2) ∧
      ∀ u ∈ W, ∃ w ∈ F, ‖w.2-u‖ < G.s/50*(52*(G.err/G.s))^(n+1) := by
  classical
  let r := G.s/50*(52*(G.err/G.s))^(n+1)
  choose P v spec using fun u : W => G.usable fine (init u u.property) n
  have sub : W ⊆ ⋃ a : W, ball (v a) r := by
    intro u h
    refine Set.mem_iUnion.mpr ⟨⟨u,h⟩,?_⟩
    rw [mem_ball,dist_eq_norm,norm_sub_rev]
    exact (spec ⟨u,h⟩).2.2
  obtain ⟨J,hJ⟩ := compact.elim_finite_subcover _ (fun _ => isOpen_ball) sub
  refine ⟨J.image (fun a => (P a,v a)),?_,?_⟩
  · intro w hw
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨(spec a).1,(spec a).2.1⟩
  · intro u hu
    obtain ⟨a,ha,h⟩ := Set.mem_iUnion₂.mp (hJ hu)
    rw [mem_ball,dist_eq_norm,norm_sub_rev] at h
    exact ⟨_,Finset.mem_image.mpr ⟨a,ha,rfl⟩,h⟩

end RegularDissection.Frame.Direct.Diagram
