import NearFeeds
import NearPrivateRules
namespace BitScale.Digits
open Fraction KleinSwap
variable {b : ℕ} {D : Finset ℕ}
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
theorem certRow000 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (0,false,false))))) (((concreteArray b D).row i (.inr (.inl (0,false,false)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 1) (.priv i 3) (.rowSink i 0) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 3).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 1) (Two (inner (D:=D) i 1) (priv i 3) (rowSink i 0))
  apply consSeal
  · exact personal i 1 3 (by simp) (outsideM 1) rfl
  · apply endSeal;exact t
theorem certRow001 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (0,false,true))))) (((concreteArray b D).row i (.inr (.inl (0,false,true)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 1) (.priv i 0) (.rowSink i 0) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 0).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 1) (Two (inner (D:=D) i 1) (priv i 0) (rowSink i 0))
  apply consSeal
  · exact personal i 1 0 (by simp) (outsideM 1) rfl
  · apply endSeal;exact t
theorem certRow010 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (0,true,false))))) (((concreteArray b D).row i (.inr (.inl (0,true,false)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 2) (.priv i 3) (.rowSink i 0) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 3).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 2) (Two (inner (D:=D) i 2) (priv i 3) (rowSink i 0))
  apply consSeal
  · exact personal i 2 3 (by simp) (outsideM 2) rfl
  · apply endSeal;exact t
theorem certRow011 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (0,true,true))))) (((concreteArray b D).row i (.inr (.inl (0,true,true)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 2) (.priv i 0) (.rowSink i 0) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 0).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 2) (Two (inner (D:=D) i 2) (priv i 0) (rowSink i 0))
  apply consSeal
  · exact personal i 2 0 (by simp) (outsideM 2) rfl
  · apply endSeal;exact t
theorem certRow100 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (1,false,false))))) (((concreteArray b D).row i (.inr (.inl (1,false,false)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 0) (.priv i 0) (.rowSink i 1) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 0).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 0) (Two (inner (D:=D) i 0) (priv i 0) (rowSink i 1))
  apply consSeal
  · exact personal i 0 0 (by simp) (outsideM 0) rfl
  · apply endSeal;exact t
theorem certRow101 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (1,false,true))))) (((concreteArray b D).row i (.inr (.inl (1,false,true)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 0) (.priv i 1) (.rowSink i 1) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 1).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 0) (Two (inner (D:=D) i 0) (priv i 1) (rowSink i 1))
  apply consSeal
  · exact personal i 0 1 (by simp) (outsideM 0) rfl
  · apply endSeal;exact t
theorem certRow110 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (1,true,false))))) (((concreteArray b D).row i (.inr (.inl (1,true,false)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 3) (.priv i 0) (.rowSink i 1) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 0).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 3) (Two (outer (b:=b) (D:=D) 0) (priv i 0) (rowSink i 1))
  apply consSeal
  · exact outside i 0 0 (by simp)
  · apply endSeal;exact t
theorem certRow111 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (1,true,true))))) (((concreteArray b D).row i (.inr (.inl (1,true,true)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 3) (.priv i 1) (.rowSink i 1) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 1).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 3) (Two (outer (b:=b) (D:=D) 0) (priv i 1) (rowSink i 1))
  apply consSeal
  · exact outside i 0 1 (by simp)
  · apply endSeal;exact t
theorem certRow200 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (2,false,false))))) (((concreteArray b D).row i (.inr (.inl (2,false,false)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 2) (.priv i 0) (.rowSink i 2) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 0).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 2) (Two (inner (D:=D) i 2) (priv i 0) (rowSink i 2))
  apply consSeal
  · exact personal i 2 0 (by simp) (outsideM 2) rfl
  · apply endSeal;exact t
theorem certRow201 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (2,false,true))))) (((concreteArray b D).row i (.inr (.inl (2,false,true)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 2) (.priv i 1) (.rowSink i 2) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 1).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 2) (Two (inner (D:=D) i 2) (priv i 1) (rowSink i 2))
  apply consSeal
  · exact personal i 2 1 (by simp) (outsideM 2) rfl
  · apply endSeal;exact t
theorem certRow210 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (2,true,false))))) (((concreteArray b D).row i (.inr (.inl (2,true,false)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 5) (.priv i 0) (.rowSink i 2) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 0).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 5) (Two (outer (b:=b) (D:=D) 2) (priv i 0) (rowSink i 2))
  apply consSeal
  · exact outside i 2 0 (by simp)
  · apply endSeal;exact t
theorem certRow211 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (2,true,true))))) (((concreteArray b D).row i (.inr (.inl (2,true,true)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 5) (.priv i 1) (.rowSink i 2) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 1).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 5) (Two (outer (b:=b) (D:=D) 2) (priv i 1) (rowSink i 2))
  apply consSeal
  · exact outside i 2 1 (by simp)
  · apply endSeal;exact t
theorem certRow300 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (3,false,false))))) (((concreteArray b D).row i (.inr (.inl (3,false,false)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 4) (.ref 0) (.rowSink i 3) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      simp [phi,raw] <;> omega
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 4) (Two (outer (b:=b) (D:=D) 1) (ref (b:=b) (D:=D) 0) (rowSink i 3))
  apply consSeal
  · exact reference (b:=b) 1 0 (by simp)
  · apply endSeal;exact t
theorem certRow301 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (3,false,true))))) (((concreteArray b D).row i (.inr (.inl (3,false,true)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 4) (.priv i 0) (.rowSink i 3) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 0).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 4) (Two (outer (b:=b) (D:=D) 1) (priv i 0) (rowSink i 3))
  apply consSeal
  · exact outside i 1 0 (by simp)
  · apply endSeal;exact t
theorem certRow310 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (3,true,false))))) (((concreteArray b D).row i (.inr (.inl (3,true,false)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 5) (.ref 0) (.rowSink i 3) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      simp [phi,raw] <;> omega
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 5) (Two (outer (b:=b) (D:=D) 2) (ref (b:=b) (D:=D) 0) (rowSink i 3))
  apply consSeal
  · exact reference (b:=b) 2 0 (by simp)
  · apply endSeal;exact t
theorem certRow311 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (3,true,true))))) (((concreteArray b D).row i (.inr (.inl (3,true,true)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 5) (.priv i 0) (.rowSink i 3) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 0).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 5) (Two (outer (b:=b) (D:=D) 2) (priv i 0) (rowSink i 3))
  apply consSeal
  · exact outside i 2 0 (by simp)
  · apply endSeal;exact t
theorem certRow400 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (4,false,false))))) (((concreteArray b D).row i (.inr (.inl (4,false,false)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 0) (.priv i 0) (.rowSink i 4) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 0).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 0) (Two (inner (D:=D) i 0) (priv i 0) (rowSink i 4))
  apply consSeal
  · exact personal i 0 0 (by simp) (outsideM 0) rfl
  · apply endSeal;exact t
theorem certRow401 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (4,false,true))))) (((concreteArray b D).row i (.inr (.inl (4,false,true)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 0) (.priv i 2) (.rowSink i 4) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 2).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 0) (Two (inner (D:=D) i 0) (priv i 2) (rowSink i 4))
  apply consSeal
  · exact personal i 0 2 (by simp) (outsideM 0) rfl
  · apply endSeal;exact t
theorem certRow410 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (4,true,false))))) (((concreteArray b D).row i (.inr (.inl (4,true,false)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 3) (.priv i 0) (.rowSink i 4) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 0).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 3) (Two (outer (b:=b) (D:=D) 0) (priv i 0) (rowSink i 4))
  apply consSeal
  · exact outside i 0 0 (by simp)
  · apply endSeal;exact t
theorem certRow411 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (4,true,true))))) (((concreteArray b D).row i (.inr (.inl (4,true,true)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 3) (.priv i 2) (.rowSink i 4) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 2).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 3) (Two (outer (b:=b) (D:=D) 0) (priv i 2) (rowSink i 4))
  apply consSeal
  · exact outside i 0 2 (by simp)
  · apply endSeal;exact t
theorem certRow500 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (5,false,false))))) (((concreteArray b D).row i (.inr (.inl (5,false,false)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 2) (.priv i 0) (.rowSink i 5) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 0).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 2) (Two (inner (D:=D) i 2) (priv i 0) (rowSink i 5))
  apply consSeal
  · exact personal i 2 0 (by simp) (outsideM 2) rfl
  · apply endSeal;exact t
theorem certRow501 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (5,false,true))))) (((concreteArray b D).row i (.inr (.inl (5,false,true)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 2) (.priv i 2) (.rowSink i 5) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 2).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 2) (Two (inner (D:=D) i 2) (priv i 2) (rowSink i 5))
  apply consSeal
  · exact personal i 2 2 (by simp) (outsideM 2) rfl
  · apply endSeal;exact t
theorem certRow510 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (5,true,false))))) (((concreteArray b D).row i (.inr (.inl (5,true,false)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 4) (.priv i 0) (.rowSink i 5) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 0).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 4) (Two (outer (b:=b) (D:=D) 1) (priv i 0) (rowSink i 5))
  apply consSeal
  · exact outside i 1 0 (by simp)
  · apply endSeal;exact t
theorem certRow511 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (5,true,true))))) (((concreteArray b D).row i (.inr (.inl (5,true,true)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 4) (.priv i 2) (.rowSink i 5) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 2).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 4) (Two (outer (b:=b) (D:=D) 1) (priv i 2) (rowSink i 5))
  apply consSeal
  · exact outside i 1 2 (by simp)
  · apply endSeal;exact t
theorem certRow600 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (6,false,false))))) (((concreteArray b D).row i (.inr (.inl (6,false,false)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 3) (.ref 1) (.rowSink i 6) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      simp [phi,raw] <;> omega
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 3) (Two (outer (b:=b) (D:=D) 0) (ref (b:=b) (D:=D) 1) (rowSink i 6))
  apply consSeal
  · exact reference (b:=b) 0 1 (by simp)
  · apply endSeal;exact t
theorem certRow601 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (6,false,true))))) (((concreteArray b D).row i (.inr (.inl (6,false,true)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 3) (.priv i 0) (.rowSink i 6) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 0).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 3) (Two (outer (b:=b) (D:=D) 0) (priv i 0) (rowSink i 6))
  apply consSeal
  · exact outside i 0 0 (by simp)
  · apply endSeal;exact t
theorem certRow610 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (6,true,false))))) (((concreteArray b D).row i (.inr (.inl (6,true,false)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 5) (.ref 1) (.rowSink i 6) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      simp [phi,raw] <;> omega
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 5) (Two (outer (b:=b) (D:=D) 2) (ref (b:=b) (D:=D) 1) (rowSink i 6))
  apply consSeal
  · exact reference (b:=b) 2 1 (by simp)
  · apply endSeal;exact t
theorem certRow611 (i : Idx b) :
    Sealed (outsideM (rowStart (.inr (.inl (6,true,true))))) (((concreteArray b D).row i (.inr (.inl (6,true,true)))).1) := by
  have z := rowBounds i
  have t : Exact (outsideM 5) (.priv i 0) (.rowSink i 6) := by
    apply rowSinkRule
    · simp [charge,rowCharge] <;> omega
    · intro u
      rcases rSix u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
    · intro j u
      exact (privPos i u 0).le
    · norm_num [rowValue,phi,raw,charge,rowCharge,localPrice,outsideM] <;> omega
  change Sealed (outsideM 5) (Two (outer (b:=b) (D:=D) 2) (priv i 0) (rowSink i 6))
  apply consSeal
  · exact outside i 2 0 (by simp)
  · apply endSeal;exact t
#print axioms certRow611
end BitScale.Digits
