import NearChainRow
import NearRowCases
namespace BitScale.Digits
open Fraction KleinSwap
variable {b : ℕ} {D : Finset ℕ}
set_option maxHeartbeats 3000000
theorem rowSeal (i : Idx b) (r : RowTag) :
    Sealed (outsideM (rowStart r)) (((concreteArray b D).row i r).1) := by
  rcases r with (_|_)|⟨d,u,v⟩|t
  · apply consSeal
    · exact personal i 0 0 (by simp) (outsideM 0) rfl
    · apply endSeal;exact cycleA i
  · apply consSeal
    · exact personal i 2 1 (by simp) (outsideM 2) rfl
    · apply endSeal;exact cycleC i
  · rcases finSeven d with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases u <;> cases v
    · exact certRow000 i
    · exact certRow001 i
    · exact certRow010 i
    · exact certRow011 i
    · exact certRow100 i
    · exact certRow101 i
    · exact certRow110 i
    · exact certRow111 i
    · exact certRow200 i
    · exact certRow201 i
    · exact certRow210 i
    · exact certRow211 i
    · exact certRow300 i
    · exact certRow301 i
    · exact certRow310 i
    · exact certRow311 i
    · exact certRow400 i
    · exact certRow401 i
    · exact certRow410 i
    · exact certRow411 i
    · exact certRow500 i
    · exact certRow501 i
    · exact certRow510 i
    · exact certRow511 i
    · exact certRow600 i
    · exact certRow601 i
    · exact certRow610 i
    · exact certRow611 i
  · rcases rFour t with rfl|rfl|rfl|rfl
    · apply consSeal
      · exact outside i 0 2 (by simp)
      exact sealRowG i 3 (Or.inl rfl)
    · apply consSeal
      · exact reference 1 0 (by simp)
      apply consSeal
      · exact detourOut i
      exact sealRowG i 4 (Or.inr rfl)
    · apply consSeal
      · exact outside i 0 1 (by simp)
      exact sealRowV i 3 (Or.inl rfl)
    · apply consSeal
      · exact outside i 2 1 (by simp)
      exact sealRowV i 5 (Or.inr rfl)
#print axioms rowSeal
end BitScale.Digits
