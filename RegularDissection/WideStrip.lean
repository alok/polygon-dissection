import RegularDissection.Normalize

/-! Arbitrarily many adjacent descending blocks can share a fixed reserve.
This is the single fixed-width strip that will later be repeated. -/
namespace RegularDissection.Tri
variable {m : ℕ}

def blank (n : ℕ) : Word := List.replicate n 0
@[simp] theorem blank_length (n : ℕ) : (blank n).length = n := List.length_replicate
theorem blank_add (n k : ℕ) : blank (n+k) = blank n ++ blank k := List.replicate_add n k 0

theorem Play.stair {i j : ℤ} (he : i ≡ j [ZMOD m]) (k : ℕ) :
    Play m (stair i k) (stair j k) := by
  induction k generalizing i j with
  | zero => exact .refl _
  | succ k ih => exact (Play.residue he).join (ih (he.sub_right 1))

theorem pad [NeZero m] (i : ℤ) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      Play m (blank n ++ blank (span m)) (blank n ++ stair i (span m)) ∧
      Play m (blank (span m) ++ blank n) (stair i (span m) ++ blank n) := by
  obtain ⟨k,hl,hr⟩ := stair_play m i
  refine ⟨m*k,?_⟩
  intro n hn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  constructor
  · rw [Nat.add_comm,blank_add,List.append_assoc,List.append_assoc]
    exact hl.left _
  rw [blank_add,← List.append_assoc,← List.append_assoc (stair _ _)]
  exact hr.right _

theorem expand_stair [NeZero m] (i : ℤ) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ q : ℕ,
      Play m (blank (n+span m*q)) (blank n ++ stair i (span m*q)) ∧
      Play m (blank (span m*q+n)) (stair i (span m*q) ++ blank n) := by
  obtain ⟨B,hB⟩ := pad (m := m) i
  refine ⟨B,?_⟩
  intro n hn q
  have step (k : ℕ) (hk : m ∣ k) (l : ℕ) :
      Play m (stair i l) (stair (i-k) l) := by
    apply Play.stair
    symm
    apply Int.modEq_iff_dvd.mpr
    rw [sub_sub_cancel]; exact_mod_cast hk
  have hm : m ∣ span m := dvd_mul_left _ _
  induction q with
  | zero => simp only [Nat.mul_zero,add_zero,zero_add,stair,List.nil_append,List.append_nil]
            exact ⟨.refl _,.refl _⟩
  | succ q ih =>
    constructor
    · rw [Nat.mul_succ,← Nat.add_assoc,blank_add (n+_),stair_add]
      have hh := (hB (n+span m*q) (by omega)).1
      refine hh.trans ?_
      have h := ih.1.join (step _ (dvd_mul_of_dvd_left hm q) (span m))
      simpa only [List.append_assoc] using h
    rw [Nat.mul_succ,Nat.add_comm (span m*q),Nat.add_assoc,blank_add (span m),stair_add]
    have hh := (hB (span m*q+n) (by omega)).2
    refine hh.trans ?_
    have h := ih.2.trans ((step _ hm (span m*q)).right (blank n))
    simpa only [List.append_assoc] using h.left (stair i (span m))

end RegularDissection.Tri
