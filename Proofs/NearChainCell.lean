import NearAttach
import NearPrivateRules
namespace BitScale.Digits
open Fraction KleinSwap Finset
variable {b : ℕ} {D : Finset ℕ}
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
theorem actualCell {i j : Physical b} (m : (i,j) ∈ cellX b D) :
    cellJoint D i j = .inr (.inl ⟨(i.val,j.val),(mem_filter.mp m).2⟩) := by
  rw [cellJoint,dite_eq_left (mem_filter.mp m).2]
theorem sealCellG (i : Idx b) (j : Physical b) (r : Fin 3) (hr : r=0 ∨ r=1) :
    Sealed (insideM i r) (((concreteArray b D).cellLine j).gLine) := by
  rintro ⟨x,y⟩ e
  change Exact _ (view x) (view y)
  have on := innerG i j e
  have cost : charge (view x) (view y) = chainW (x,y) := by
    cases cellGArc j e with
    | empty => rfl
    | first k m | last k m => rw [actualCell m];rfl
    | next k l m n _ => rw [actualCell m,actualCell n];rfl
  have allow : ∀ q, usable q (view y) := by
    intro u
    cases cellGArc j e with
    | empty | last => trivial
    | first k m => rw [actualCell m];trivial
    | next k l m n _ => rw [actualCell n];trivial
  have family (k : Idx b) := innerG k j e
  have fromP (k : Idx b) (s : Fin 6) (h : s.val < 3) :
      phi (some k,s) (view x) = innerVal k s (innerEntry k x) := by
    cases cellGArc j e with
    | empty | first =>
      rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;>
        simp [view,phi,raw,colPrice,innerEntry,sig,innerVal,cell,Z,X]
    | next k l m n _ | last k m => rw [actualCell m];rfl
  have target (k : Idx b) (s : Fin 6) : phi (some k,s) (view y) = innerVal k s (innerEntry k y) := by
    cases cellGArc j e with
    | empty | last => rfl
    | first k m => rw [actualCell m];rfl
    | next k l m n _ => rw [actualCell n];rfl
  have zero (s : Fin 6) : phi (none,s) (view x) = 0 ∧ phi (none,s) (view y) = 0 := by
    cases cellGArc j e with
    | empty => exact ⟨rfl,rfl⟩
    | first k m | last k m => rw [actualCell m];exact ⟨rfl,rfl⟩
    | next k l m n _ => rw [actualCell m,actualCell n];exact ⟨rfl,rfl⟩
  obtain ⟨p,a,c,d⟩ := on
  refine ⟨⟨cost.symm ▸ p,fun u _ _ => ⟨allow _,?_⟩⟩,?_⟩
  · rename_i valid _
    rcases u with ⟨_|k,s⟩
    · rw [(zero s).1,(zero s).2,cost];omega
    have h : s.val < 3 := valid.resolve_left (by simp)
    rw [cost,target,fromP _ _ h]
    obtain ⟨_,f,g,t⟩ := family k
    unfold innerVal;split_ifs <;> omega
  · unfold insideM
    rw [cost,target,fromP i _ (show r.val < 3 from r.isLt)]
    rcases hr with rfl|rfl <;> norm_num [innerVal,ir] <;> omega
theorem sealCellV (i : Idx b) (j : Physical b) (r : Fin 3) (hr : r=0 ∨ r=2) :
    Sealed (insideM i r) (((concreteArray b D).cellLine j).vLine) := by
  rintro ⟨x,y⟩ e
  change Exact _ (view x) (view y)
  have on := innerV i j e
  have cost : charge (view x) (view y) = chainW (x,y) := by
    cases cellVArc j e with
    | empty => rfl
    | first k m | last k m => rw [actualCell m];rfl
    | next k l m n _ => rw [actualCell m,actualCell n];rfl
  have allow : ∀ q, usable q (view y) := by
    intro u
    cases cellVArc j e with
    | empty | last => trivial
    | first k m => rw [actualCell m];trivial
    | next k l m n _ => rw [actualCell n];trivial
  have family (k : Idx b) := innerV k j e
  have fromP (k : Idx b) (s : Fin 6) (h : s.val < 3) :
      phi (some k,s) (view x) = innerVal k s (innerEntry k x) := by
    cases cellVArc j e with
    | empty | first =>
      rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;>
        simp [view,phi,raw,colPrice,innerEntry,sig,innerVal,cell,Z,X]
    | next k l m n _ | last k m => rw [actualCell m];rfl
  have target (k : Idx b) (s : Fin 6) : phi (some k,s) (view y) = innerVal k s (innerEntry k y) := by
    cases cellVArc j e with
    | empty | last => rfl
    | first k m => rw [actualCell m];rfl
    | next k l m n _ => rw [actualCell n];rfl
  have zero (s : Fin 6) : phi (none,s) (view x) = 0 ∧ phi (none,s) (view y) = 0 := by
    cases cellVArc j e with
    | empty => exact ⟨rfl,rfl⟩
    | first k m | last k m => rw [actualCell m];exact ⟨rfl,rfl⟩
    | next k l m n _ => rw [actualCell m,actualCell n];exact ⟨rfl,rfl⟩
  obtain ⟨p,a,c,d⟩ := on
  refine ⟨⟨cost.symm ▸ p,fun u _ _ => ⟨allow _,?_⟩⟩,?_⟩
  · rename_i valid _
    rcases u with ⟨_|k,s⟩
    · rw [(zero s).1,(zero s).2,cost];omega
    have h : s.val < 3 := valid.resolve_left (by simp)
    rw [cost,target,fromP _ _ h]
    obtain ⟨_,f,g,t⟩ := family k
    unfold innerVal;split_ifs <;> omega
  · unfold insideM
    rw [cost,target,fromP i _ (show r.val < 3 from r.isLt)]
    rcases hr with rfl|rfl <;> norm_num [innerVal,ir] <;> omega
#print axioms sealCellG
#print axioms sealCellV
end BitScale.Digits
