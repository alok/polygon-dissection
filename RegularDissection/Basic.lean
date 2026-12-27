import OddFour.Basic

/-! Finite congruent dissections, with arbitrary indices for the construction. -/
open Set
open OddFour (Plane polygon Polygonal)

namespace RegularDissection

/-- Each isometry acts on the entire prototype. Only boundaries may be shared. -/
def Dissects {ι : Type*} (T P : Set Plane) (f : ι → (Plane ≃ᵢ Plane)) : Prop :=
  Polygonal P ∧ (⋃ i, f i '' P) = T ∧
    Pairwise fun i j => Disjoint (interior (f i '' P)) (interior (f j '' P))

def CanDissect (n k : ℕ) : Prop :=
  ∃ P : Set Plane, ∃ f : Fin k → (Plane ≃ᵢ Plane), Dissects (polygon n) P f

theorem Dissects.reindex {ι κ : Type*} {T P : Set Plane} {f : ι → (Plane ≃ᵢ Plane)}
    (h : Dissects T P f) (e : κ ≃ ι) : Dissects T P (f ∘ e) :=
  ⟨h.1, (e.surjective.iUnion_comp fun i => f i '' P).trans h.2.1,
    fun _ _ hij => h.2.2 (e.injective.ne hij)⟩

theorem Dissects.canDissect {ι : Type*} [Fintype ι] {n k : ℕ}
    {P : Set Plane} {f : ι → (Plane ≃ᵢ Plane)}
    (h : Dissects (polygon n) P f) (hk : Fintype.card ι = k) : CanDissect n k :=
  ⟨P, _, h.reindex (Fintype.equivFinOfCardEq hk).symm⟩

/-- The two sufficient conditions are separate research goals. -/
def DividesFourSides : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ∣ 4 * n → CanDissect n k

def SidesDivideTwice : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → n ∣ 2 * k → CanDissect n k

end RegularDissection
