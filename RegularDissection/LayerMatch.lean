import RegularDissection.LayerBuild

/-! Opposite reserves. The two profiles together supply exactly the
required residues on a sloping strip. -/
namespace RegularDissection.Tri
open Set
variable {m n : ℕ} {f g : Height} {i : ℤ}

theorem match_halves (hd : m ∣ n)
    (hf : Profile m (blank n ++ stair i n) f)
    (hg : Profile m (stair i n ++ blank n) g)
    (x : ℤ) (hx : Col (n+n) x) : f x + g x ≡ i-x [ZMOD m] := by
  have hf' := hf.matching ((Profile.constant m n 0).append (Profile.stair m n i)) x
    (by simpa using hx)
  have hg' := hg.matching ((Profile.stair m n i).append (Profile.constant m n 0)) x
    (by simpa using hx)
  have h := hf'.add hg'
  simp only [List.length_replicate,stair_length,splice] at h
  by_cases hb : x < n
  · simpa only [ite_eq_left hb,zero_add] using h
  simp only [ite_eq_right hb,add_zero] at h
  refine h.trans ?_
  rw [show i-(x-n)=i-x+n by omega]
  exact Int.add_modEq_left_iff.mpr (by exact_mod_cast hd)

theorem upper_panel (c : ℤ) (hl : Layout m (panel n 0 g)) :
    Layout m (panel n (fun x => c-x-g x) (fun x => c-x)) := by
  let v : Point := (0,c-1)
  have he : panel n (fun x => c-x-g x) (fun x => c-x) =
      (v+·) '' (Neg.neg '' (swap '' panel n 0 g)) := by
    ext ⟨x,y⟩
    have hin (p : Point) : p ∈ Neg.neg '' (swap '' panel n 0 g) ↔
        -swap p ∈ panel n 0 g := by
      have hs (q : Point) : -swap (-swap q) = q := by simp [swap]
      constructor
      · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩; rwa [hs]
      exact fun h => ⟨_,⟨_,h,rfl⟩,hs _⟩
    rw [shift_mem,hin]
    simp only [panel,swap,mem_ofPred_eq,v,Prod.neg_mk,Prod.fst_sub,Prod.snd_sub,
      neg_neg,sub_zero,Pi.zero_apply]
    exact and_congr_right fun _ => by omega
  rw [he]; exact hl.swap.neg.shift _

def sloping (n : ℕ) (c : ℤ) := panel n 0 (fun x => c-x)

theorem match_strip (hm : 2 ≤ m) (hd : m ∣ n)
    (hf : Play m (blank (n+n)) (blank n ++ stair i n))
    (hg : Play m (blank (n+n)) (stair i n ++ blank n)) :
    ∃ H : ℤ, ∀ c : ℤ, c ≡ i [ZMOD m] → (n+n:ℕ)+H ≤ c → Layout m (sloping (n+n) c) := by
  obtain ⟨f,hf',hf₀,hf₁⟩ := hf.raised hm
  obtain ⟨g,hg',hg₀,hg₁⟩ := hg.raised hm
  obtain ⟨H,hH⟩ := ceiling (n+n) (fun x => f x+g x)
  refine ⟨H,?_⟩
  intro c hc h
  have ht x (hx : Col (n+n) x) : f x ≤ c-x-g x := by
    have := hH x hx
    unfold Col at hx; omega
  have hu x (hx : Col (n+n) x) : c-x-g x ≤ c-x := sub_le_self _ (hg₀ x hx)
  have hv : Layout m (panel (n+n) f (fun x => c-x-g x)) := by
    apply vertical (by omega)
    intro x hx
    refine ⟨ht x hx,?_⟩
    have he := (match_halves hd hf' hg' x hx).trans (hc.symm.sub_right x)
    simpa only [add_sub_cancel_right] using he.sub_right (g x)
  exact panel_split (fun x hx => ⟨hf₀ x hx,(ht x hx).trans (hu x hx)⟩) hf₁
    (panel_split (fun x hx => ⟨ht x hx,hu x hx⟩) hv (upper_panel c hg₁))

end RegularDissection.Tri
