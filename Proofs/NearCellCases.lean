import NearFeeds
import NearPrivateRules
namespace BitScale.Digits
open Fraction KleinSwap
variable {b : ℕ} {D : Finset ℕ}
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
theorem certCell000 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (0,false,false)))) (((concreteArray b D).cell i j (.inl (0,false,false))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 0) (.sig (phys i j) 1) (.cellSink (key i j) 0) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 0) (Two (inner (D:=D) i 0) (sig (phys i j) 1) (cellSink (key i j) 0))
  apply consSeal
  · exact signal i j 0 1
  · apply endSeal;exact t
theorem certCell001 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (0,false,true)))) (((concreteArray b D).cell i j (.inl (0,false,true))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 0) (.sig (phys i j) 0) (.cellSink (key i j) 0) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 0) (Two (inner (D:=D) i 0) (sig (phys i j) 0) (cellSink (key i j) 0))
  apply consSeal
  · exact signal i j 0 0
  · apply endSeal;exact t
theorem certCell010 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (0,true,false)))) (((concreteArray b D).cell i j (.inl (0,true,false))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 1) (.sig (phys i j) 1) (.cellSink (key i j) 0) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 1) (Two (inner (D:=D) i 1) (sig (phys i j) 1) (cellSink (key i j) 0))
  apply consSeal
  · exact signal i j 1 1
  · apply endSeal;exact t
theorem certCell011 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (0,true,true)))) (((concreteArray b D).cell i j (.inl (0,true,true))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 1) (.sig (phys i j) 0) (.cellSink (key i j) 0) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 1) (Two (inner (D:=D) i 1) (sig (phys i j) 0) (cellSink (key i j) 0))
  apply consSeal
  · exact signal i j 1 0
  · apply endSeal;exact t
theorem certCell100 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (1,false,false)))) (((concreteArray b D).cell i j (.inl (1,false,false))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 0) (.sig (phys i j) 2) (.cellSink (key i j) 1) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 0) (Two (inner (D:=D) i 0) (sig (phys i j) 2) (cellSink (key i j) 1))
  apply consSeal
  · exact signal i j 0 2
  · apply endSeal;exact t
theorem certCell101 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (1,false,true)))) (((concreteArray b D).cell i j (.inl (1,false,true))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 0) (.sig (phys i j) 1) (.cellSink (key i j) 1) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 0) (Two (inner (D:=D) i 0) (sig (phys i j) 1) (cellSink (key i j) 1))
  apply consSeal
  · exact signal i j 0 1
  · apply endSeal;exact t
theorem certCell110 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (1,true,false)))) (((concreteArray b D).cell i j (.inl (1,true,false))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 2) (.sig (phys i j) 2) (.cellSink (key i j) 1) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 2) (Two (inner (D:=D) i 2) (sig (phys i j) 2) (cellSink (key i j) 1))
  apply consSeal
  · exact signal i j 2 2
  · apply endSeal;exact t
theorem certCell111 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (1,true,true)))) (((concreteArray b D).cell i j (.inl (1,true,true))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 2) (.sig (phys i j) 1) (.cellSink (key i j) 1) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 2) (Two (inner (D:=D) i 2) (sig (phys i j) 1) (cellSink (key i j) 1))
  apply consSeal
  · exact signal i j 2 1
  · apply endSeal;exact t
theorem certCell200 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (2,false,false)))) (((concreteArray b D).cell i j (.inl (2,false,false))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 1) (.sig (phys i j) 2) (.cellSink (key i j) 2) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 1) (Two (inner (D:=D) i 1) (sig (phys i j) 2) (cellSink (key i j) 2))
  apply consSeal
  · exact signal i j 1 2
  · apply endSeal;exact t
theorem certCell201 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (2,false,true)))) (((concreteArray b D).cell i j (.inl (2,false,true))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 1) (.sig (phys i j) 0) (.cellSink (key i j) 2) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 1) (Two (inner (D:=D) i 1) (sig (phys i j) 0) (cellSink (key i j) 2))
  apply consSeal
  · exact signal i j 1 0
  · apply endSeal;exact t
theorem certCell210 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (2,true,false)))) (((concreteArray b D).cell i j (.inl (2,true,false))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 2) (.sig (phys i j) 2) (.cellSink (key i j) 2) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 2) (Two (inner (D:=D) i 2) (sig (phys i j) 2) (cellSink (key i j) 2))
  apply consSeal
  · exact signal i j 2 2
  · apply endSeal;exact t
theorem certCell211 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (2,true,true)))) (((concreteArray b D).cell i j (.inl (2,true,true))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 2) (.sig (phys i j) 0) (.cellSink (key i j) 2) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 2) (Two (inner (D:=D) i 2) (sig (phys i j) 0) (cellSink (key i j) 2))
  apply consSeal
  · exact signal i j 2 0
  · apply endSeal;exact t
theorem certCell300 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (3,false,false)))) (((concreteArray b D).cell i j (.inl (3,false,false))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 0) (.sig (phys i j) 3) (.cellSink (key i j) 3) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 0) (Two (inner (D:=D) i 0) (sig (phys i j) 3) (cellSink (key i j) 3))
  apply consSeal
  · exact signal i j 0 3
  · apply endSeal;exact t
theorem certCell301 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (3,false,true)))) (((concreteArray b D).cell i j (.inl (3,false,true))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 0) (.sig (phys i j) 2) (.cellSink (key i j) 3) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 0) (Two (inner (D:=D) i 0) (sig (phys i j) 2) (cellSink (key i j) 3))
  apply consSeal
  · exact signal i j 0 2
  · apply endSeal;exact t
theorem certCell310 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (3,true,false)))) (((concreteArray b D).cell i j (.inl (3,true,false))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 1) (.sig (phys i j) 3) (.cellSink (key i j) 3) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 1) (Two (inner (D:=D) i 1) (sig (phys i j) 3) (cellSink (key i j) 3))
  apply consSeal
  · exact signal i j 1 3
  · apply endSeal;exact t
theorem certCell311 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (3,true,true)))) (((concreteArray b D).cell i j (.inl (3,true,true))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 1) (.sig (phys i j) 2) (.cellSink (key i j) 3) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 1) (Two (inner (D:=D) i 1) (sig (phys i j) 2) (cellSink (key i j) 3))
  apply consSeal
  · exact signal i j 1 2
  · apply endSeal;exact t
theorem certCell400 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (4,false,false)))) (((concreteArray b D).cell i j (.inl (4,false,false))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 1) (.sig (phys i j) 3) (.cellSink (key i j) 4) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 1) (Two (inner (D:=D) i 1) (sig (phys i j) 3) (cellSink (key i j) 4))
  apply consSeal
  · exact signal i j 1 3
  · apply endSeal;exact t
theorem certCell401 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (4,false,true)))) (((concreteArray b D).cell i j (.inl (4,false,true))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 1) (.sig (phys i j) 1) (.cellSink (key i j) 4) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 1) (Two (inner (D:=D) i 1) (sig (phys i j) 1) (cellSink (key i j) 4))
  apply consSeal
  · exact signal i j 1 1
  · apply endSeal;exact t
theorem certCell410 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (4,true,false)))) (((concreteArray b D).cell i j (.inl (4,true,false))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 2) (.sig (phys i j) 3) (.cellSink (key i j) 4) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 2) (Two (inner (D:=D) i 2) (sig (phys i j) 3) (cellSink (key i j) 4))
  apply consSeal
  · exact signal i j 2 3
  · apply endSeal;exact t
theorem certCell411 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (4,true,true)))) (((concreteArray b D).cell i j (.inl (4,true,true))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 2) (.sig (phys i j) 1) (.cellSink (key i j) 4) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 2) (Two (inner (D:=D) i 2) (sig (phys i j) 1) (cellSink (key i j) 4))
  apply consSeal
  · exact signal i j 2 1
  · apply endSeal;exact t
theorem certCell500 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (5,false,false)))) (((concreteArray b D).cell i j (.inl (5,false,false))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 0) (.sig (phys i j) 4) (.cellSink (key i j) 5) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 0) (Two (inner (D:=D) i 0) (sig (phys i j) 4) (cellSink (key i j) 5))
  apply consSeal
  · exact signal i j 0 4
  · apply endSeal;exact t
theorem certCell501 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (5,false,true)))) (((concreteArray b D).cell i j (.inl (5,false,true))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 0) (.sig (phys i j) 3) (.cellSink (key i j) 5) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 0) (Two (inner (D:=D) i 0) (sig (phys i j) 3) (cellSink (key i j) 5))
  apply consSeal
  · exact signal i j 0 3
  · apply endSeal;exact t
theorem certCell510 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (5,true,false)))) (((concreteArray b D).cell i j (.inl (5,true,false))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 2) (.sig (phys i j) 4) (.cellSink (key i j) 5) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 2) (Two (inner (D:=D) i 2) (sig (phys i j) 4) (cellSink (key i j) 5))
  apply consSeal
  · exact signal i j 2 4
  · apply endSeal;exact t
theorem certCell511 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (5,true,true)))) (((concreteArray b D).cell i j (.inl (5,true,true))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 2) (.sig (phys i j) 3) (.cellSink (key i j) 5) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 2) (Two (inner (D:=D) i 2) (sig (phys i j) 3) (cellSink (key i j) 5))
  apply consSeal
  · exact signal i j 2 3
  · apply endSeal;exact t
theorem certCell600 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (6,false,false)))) (((concreteArray b D).cell i j (.inl (6,false,false))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 1) (.sig (phys i j) 4) (.cellSink (key i j) 6) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 1) (Two (inner (D:=D) i 1) (sig (phys i j) 4) (cellSink (key i j) 6))
  apply consSeal
  · exact signal i j 1 4
  · apply endSeal;exact t
theorem certCell601 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (6,false,true)))) (((concreteArray b D).cell i j (.inl (6,false,true))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 1) (.sig (phys i j) 0) (.cellSink (key i j) 6) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 1) (Two (inner (D:=D) i 1) (sig (phys i j) 0) (cellSink (key i j) 6))
  apply consSeal
  · exact signal i j 1 0
  · apply endSeal;exact t
theorem certCell610 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (6,true,false)))) (((concreteArray b D).cell i j (.inl (6,true,false))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 2) (.sig (phys i j) 4) (.cellSink (key i j) 6) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 2) (Two (inner (D:=D) i 2) (sig (phys i j) 4) (cellSink (key i j) 6))
  apply consSeal
  · exact signal i j 2 4
  · apply endSeal;exact t
theorem certCell611 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inl (6,true,true)))) (((concreteArray b D).cell i j (.inl (6,true,true))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 2) (.sig (phys i j) 0) (.cellSink (key i j) 6) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 2) (Two (inner (D:=D) i 2) (sig (phys i j) 0) (cellSink (key i j) 6))
  apply consSeal
  · exact signal i j 2 0
  · apply endSeal;exact t
theorem certCell700 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inr (.inl (0,false))))) (((concreteArray b D).cell i j (.inr (.inl (0,false)))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 0) (.sig (phys i j) 0) (.cellSink (key i j) 7) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 0) (Two (inner (D:=D) i 0) (sig (phys i j) 0) (cellSink (key i j) 7))
  apply consSeal
  · exact signal i j 0 0
  · apply endSeal;exact t
theorem certCell701 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inr (.inl (0,true))))) (((concreteArray b D).cell i j (.inr (.inl (0,true)))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 0) (.priv i 0) (.cellSink (key i j) 7) := by
    apply privSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 0) (Two (inner (D:=D) i 0) (priv i 0) (cellSink (key i j) 7))
  apply consSeal
  · exact personal i 0 0 (by simp) (insideM i 0) rfl
  · apply endSeal;exact t
theorem certCell710 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inr (.inl (1,false))))) (((concreteArray b D).cell i j (.inr (.inl (1,false)))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 1) (.sig (phys i j) 0) (.cellSink (key i j) 7) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 1) (Two (inner (D:=D) i 1) (sig (phys i j) 0) (cellSink (key i j) 7))
  apply consSeal
  · exact signal i j 1 0
  · apply endSeal;exact t
theorem certCell711 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inr (.inl (1,true))))) (((concreteArray b D).cell i j (.inr (.inl (1,true)))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 1) (.priv i 0) (.cellSink (key i j) 7) := by
    apply privSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 1) (Two (inner (D:=D) i 1) (priv i 0) (cellSink (key i j) 7))
  apply consSeal
  · exact personal i 1 0 (by simp) (insideM i 1) rfl
  · apply endSeal;exact t
theorem certCell720 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inr (.inl (2,false))))) (((concreteArray b D).cell i j (.inr (.inl (2,false)))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 2) (.sig (phys i j) 0) (.cellSink (key i j) 7) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 2) (Two (inner (D:=D) i 2) (sig (phys i j) 0) (cellSink (key i j) 7))
  apply consSeal
  · exact signal i j 2 0
  · apply endSeal;exact t
theorem certCell721 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inr (.inl (2,true))))) (((concreteArray b D).cell i j (.inr (.inl (2,true)))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 2) (.priv i 0) (.cellSink (key i j) 7) := by
    apply privSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 2) (Two (inner (D:=D) i 2) (priv i 0) (cellSink (key i j) 7))
  apply consSeal
  · exact personal i 2 0 (by simp) (insideM i 2) rfl
  · apply endSeal;exact t
theorem certCell800 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inr (.inr (.inl (false,false)))))) (((concreteArray b D).cell i j (.inr (.inr (.inl (false,false))))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 0) (.priv i 1) (.cellSink (key i j) 8) := by
    apply privSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 0) (Two (inner (D:=D) i 0) (priv i 1) (cellSink (key i j) 8))
  apply consSeal
  · exact personal i 0 1 (by simp) (insideM i 0) rfl
  · apply endSeal;exact t
theorem certCell811 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inr (.inr (.inl (false,true)))))) (((concreteArray b D).cell i j (.inr (.inr (.inl (false,true))))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 2) (.sig (phys i j) 1) (.cellSink (key i j) 8) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 2) (Two (inner (D:=D) i 2) (sig (phys i j) 1) (cellSink (key i j) 8))
  apply consSeal
  · exact signal i j 2 1
  · apply endSeal;exact t
theorem certCell900 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inr (.inr (.inl (true,false)))))) (((concreteArray b D).cell i j (.inr (.inr (.inl (true,false))))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 0) (.sig (phys i j) 1) (.cellSink (key i j) 9) := by
    apply sigSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 0) (Two (inner (D:=D) i 0) (sig (phys i j) 1) (cellSink (key i j) 9))
  apply consSeal
  · exact signal i j 0 1
  · apply endSeal;exact t
theorem certCell911 (i j : Idx b) :
    Sealed (insideM i (cellStart (.inr (.inr (.inl (true,true)))))) (((concreteArray b D).cell i j (.inr (.inr (.inl (true,true))))).1) := by
  have z := levelsNear i (phys i j)
  unfold X at z
  have t : Exact (insideM i 2) (.priv i 2) (.cellSink (key i j) 9) := by
    apply privSink
    · simp [charge,sigCharge,sigDiff,X] <;> omega
    · intro u h
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X] <;> omega
    · norm_num [cellValue,colPrice,localPrice,charge,sigCharge,sigDiff,X,ir] <;> omega
  change Sealed (insideM i 2) (Two (inner (D:=D) i 2) (priv i 2) (cellSink (key i j) 9))
  apply consSeal
  · exact personal i 2 2 (by simp) (insideM i 2) rfl
  · apply endSeal;exact t
#print axioms certCell911
end BitScale.Digits
