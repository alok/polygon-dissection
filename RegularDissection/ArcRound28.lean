import RegularDissection.ArcPath28
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace RegularDissection.Frame.Inward

def near (a : ℝ) : ℤ := ⌊a + 1/2⌋

theorem fractional (a : ℝ) :
    -(1/2:ℝ) ≤ a-near a ∧ a-near a < 1/2 := by
  unfold near
  constructor <;> linarith [Int.floor_le (a+1/2),Int.lt_floor_add_one (a+1/2)]

/-- A fixed half-open cell for a grid with directions (X,Y),(X,-Y). -/
def cell (X Y : ℝ) (t : ℝ × ℝ) : Prop :=
  ∃ u v : ℝ, (-(1/2:ℝ) ≤ u ∧ u < 1/2) ∧ (-(1/2:ℝ) ≤ v ∧ v < 1/2) ∧
    t = ((u+v)*X,(u-v)*Y)

theorem rounded {X Y : ℝ} (hx : 0 < X) (hy : 0 < Y) (p : ℝ × ℝ) :
    ∃ (t : ℝ × ℝ) (z : ℤ × ℤ), cell X Y t ∧ pos X Y t z = p := by
  let a := (p.1/X+p.2/Y)/2
  let b := (p.1/X-p.2/Y)/2
  let u := a-(near a:ℝ)
  let v := b-(near b:ℝ)
  refine ⟨((u+v)*X,(u-v)*Y), (near a,near b), ⟨u,v,fractional a,fractional b,rfl⟩, ?_⟩
  apply Prod.ext <;> simp only [pos,u,v,a,b]
  · linarith only [div_mul_cancel₀ p.1 hx.ne']
  · linarith only [div_mul_cancel₀ p.2 hy.ne']

theorem cell.inside {X Y : ℝ} {t : ℝ × ℝ} (hc : cell X Y t)
    (hx : 0 < X) (hy : 0 < Y) : |t.1| ≤ X ∧ |t.2| ≤ Y := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hc
  simp only [abs_mul,abs_of_pos hx,abs_of_pos hy]
  exact ⟨mul_le_of_le_one_left hx.le (abs_le.mpr (by constructor <;> linarith)),
    mul_le_of_le_one_left hy.le (abs_le.mpr (by constructor <;> linarith))⟩

/-- The whole walk is constructed from the starting point. In particular
the length, final point, simplicity and the two coordinate bounds are outputs. -/
theorem arrive {X Y C D : ℝ} (hx : 0 < X) (hy : 0 < Y) (hX : X ≤ C) (hY : Y ≤ D)
    {p : ℝ × ℝ} (hp : |p.1| ≤ C) (hq : |p.2| ≤ D) :
    ∃ P : Walk28 Y 0, P.pt X 0 = p ∧ cell X Y (P.pt X P.len) ∧
      (∀ k ≤ P.len, |(P.pt X k).1| ≤ C ∧ |(P.pt X k).2| ≤ D) ∧
      (∀ k < P.len, |(P.pt X (k+1)).1| ≤ max X (C-X)) ∧
      Set.InjOn (P.pt X) (Set.Iic P.len) := by
  obtain ⟨t,z,h,e⟩ := rounded hx hy p
  obtain ⟨a,b⟩ := h.inside hx hy
  rw [← e] at hp hq
  refine ⟨up z X b,?_,?_,fun _ hk => both z hx hy hX hY a b hp hq hk,?_,?_⟩
  · change pos X Y t (walk X Y t z 0) = p
    rwa [walk]
  · change cell X Y (pos X Y t (walk X Y t z (steps z)))
    simpa [last,pos] using h
  · intro k hk
    change |(pos X Y t (walk X Y t z (k+1))).1| ≤ _
    rw [← swap z a Y]
    apply after (across z Y a) hx hX _ hk
    rwa [swap,walk]
  · exact fun _ hi _ hj he => Walk28.unique _ hx hy hi hj he

end RegularDissection.Frame.Inward
