import RegularDissection.StarData0
import RegularDissection.StarData1
import RegularDissection.StarData2

namespace RegularDissection.Stars

theorem one_table (a : Bool) : certified false (single a) := by
  cases a
  · exact okA
  · exact okB

theorem short_tables : ShortTables := by
  constructor
  · intro a e b
    cases a <;> cases e <;> cases b
    · exact fun _ => okAA
    · exact fun _ => okAB
    · exact fun _ => okA_A
    · simp [legal]
    · simp [legal]
    · exact fun _ => okBB
    · exact fun _ => okB_A
    · exact fun _ => okB_B
  · intro a e b f c
    cases a <;> cases e <;> cases b <;> cases f <;> cases c
    · exact fun _ _ _ => okAAA
    · exact fun _ _ _ => okAAB
    · exact fun _ _ _ => okAA_A
    · simp [legal]
    · simp [legal]
    · exact fun _ _ _ => okABB
    · exact fun _ _ _ => okAB_A
    · exact fun _ _ _ => okAB_B
    · simp [legal]
    · simp [legal]
    · exact fun _ _ _ => okA_AA
    · exact fun _ _ _ => okA_AB
    · simp [legal]
    · simp [legal]
    · simp [legal]
    · simp [legal]
    · simp [legal]
    · simp [legal]
    · simp [legal]
    · simp [legal]
    · simp [legal]
    · exact fun _ _ _ => okBBB
    · exact fun _ _ _ => okBB_A
    · exact fun _ _ _ => okBB_B
    · simp [legal]
    · simp [legal]
    · exact fun _ _ _ => okB_AA
    · exact fun _ _ _ => okB_AB
    · simp [legal]
    · simp [legal]
    · simp [legal]
    · exact fun _ _ _ => okB_BB

end RegularDissection.Stars
