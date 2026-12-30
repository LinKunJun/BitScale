import NearChainCell
import NearCellCases
namespace BitScale.Digits
open Fraction KleinSwap
variable {b : ℕ} {D : Finset ℕ}
set_option maxHeartbeats 3000000
theorem cellSeal (i j : Idx b) (r : CellTag) :
    Sealed (insideM i (cellStart r)) (((concreteArray b D).cell i j r).1) := by
  rcases r with ⟨d,u,v⟩|⟨k,v⟩|⟨p,v⟩|t
  · rcases finSeven d with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases u <;> cases v
    · exact certCell000 i j
    · exact certCell001 i j
    · exact certCell010 i j
    · exact certCell011 i j
    · exact certCell100 i j
    · exact certCell101 i j
    · exact certCell110 i j
    · exact certCell111 i j
    · exact certCell200 i j
    · exact certCell201 i j
    · exact certCell210 i j
    · exact certCell211 i j
    · exact certCell300 i j
    · exact certCell301 i j
    · exact certCell310 i j
    · exact certCell311 i j
    · exact certCell400 i j
    · exact certCell401 i j
    · exact certCell410 i j
    · exact certCell411 i j
    · exact certCell500 i j
    · exact certCell501 i j
    · exact certCell510 i j
    · exact certCell511 i j
    · exact certCell600 i j
    · exact certCell601 i j
    · exact certCell610 i j
    · exact certCell611 i j
  · rcases rThree k with rfl|rfl|rfl <;> cases v
    · exact certCell700 i j
    · exact certCell701 i j
    · exact certCell710 i j
    · exact certCell711 i j
    · exact certCell720 i j
    · exact certCell721 i j
  · cases p <;> cases v
    · exact certCell800 i j
    · exact certCell811 i j
    · exact certCell900 i j
    · exact certCell911 i j
  · rcases rFour t with rfl|rfl|rfl|rfl
    · apply consSeal
      · exact signal i j 0 4
      exact sealCellG i (phys i j) 0 (Or.inl rfl)
    · apply consSeal
      · exact personal i 1 3 (by simp) (insideM i 1) rfl
      apply consSeal
      · exact detourIn i j
      exact sealCellG i (phys i j) 1 (Or.inr rfl)
    · apply consSeal
      · exact signal i j 0 1
      exact sealCellV i (phys i j) 0 (Or.inl rfl)
    · apply consSeal
      · exact signal i j 2 1
      exact sealCellV i (phys i j) 2 (Or.inr rfl)
#print axioms cellSeal
end BitScale.Digits
