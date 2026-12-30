import NearAttach
import NearPrivateRules
namespace BitScale.Digits
open Fraction KleinSwap Finset
variable {b : ℕ} {D : Finset ℕ}
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
theorem actualJoint {i j : Idx b} (m : (i,j) ∈ rowX b D) :
    rowJoint D i j = .inr (.inr (i,⟨j.val-i.val,(mem_filter.mp m).2.2⟩)) := by
  rw [rowJoint,dite_eq_left (mem_filter.mp m).2.2]
theorem sealRowG (j : Idx b) (r : Fin 6) (hr : r=3 ∨ r=4) :
    Sealed (outsideM r) (((concreteArray b D).rowLine j).gLine) := by
  rintro ⟨x,y⟩ e
  change Exact _ (view x) (view y)
  have on := outerG j e
  have cost : charge (view x) (view y) = chainW (x,y) := by
    cases rowGArc j e with
    | empty => rfl
    | first k m | last k m => rw [actualJoint m];rfl
    | next k l m n _ => rw [actualJoint m,actualJoint n];rfl
  have allow : ∀ q, usable q (view y) := by
    intro u
    cases rowGArc j e with
    | empty | last => trivial
    | first k m => rw [actualJoint m];trivial
    | next k l m n _ => rw [actualJoint n];trivial
  have fromP (u : Mode b) (h : 3 ≤ u.2.val) :
      phi u (view x) = outerVal u.2 (outerEntry x) := by
    have hs : u.2=3 ∨ u.2=4 ∨ u.2=5 := by omega
    cases rowGArc j e with
    | empty | first =>
      rcases hs with f|f|f <;>
        simp [view,phi,raw,f,localPrice,outerEntry,priv,outerVal,leftEnd,rightOuter,Z,H,L]
    | next k l m n _ | last k m => rw [actualJoint m];rfl
  have target (u : Mode b) : phi u (view y) = outerVal u.2 (outerEntry y) := by
    cases rowGArc j e with
    | empty | last => rfl
    | first k m => rw [actualJoint m];rfl
    | next k l m n _ => rw [actualJoint n];rfl
  have small (u : Mode b) (h : u.2.val < 3) : 0 ≤ phi u (view x) := by
    cases rowGArc j e with
    | empty | first => exact (privPos j u.2 2).le
    | next k l m n _ | last k m =>
      rw [actualJoint m]
      simp [view,phi,raw,outerVal,show u.2 ≠ 3 by omega,show u.2 ≠ 4 by omega,show u.2 ≠ 5 by omega]
  obtain ⟨p,a,c,d⟩ := on
  refine ⟨⟨cost.symm ▸ p,fun u _ _ => ⟨allow _,?_⟩⟩,?_⟩
  · rw [cost,target]
    by_cases h : 3 ≤ u.2.val
    · rw [fromP u h]
      rcases (show u.2=3 ∨ u.2=4 ∨ u.2=5 by omega) with g|g|g <;> simp [outerVal,g] <;> omega
    · have z := small u (by omega)
      simp [outerVal,show u.2 ≠ 3 by omega,show u.2 ≠ 4 by omega,show u.2 ≠ 5 by omega];omega
  · have hi : 3 ≤ (outsideM (b:=b) r).2.val := by change 3 ≤ r.val;omega
    rw [cost,target,fromP _ hi]
    rcases hr with rfl|rfl <;> simp [outerVal,outsideM] <;> omega
theorem sealRowV (j : Idx b) (r : Fin 6) (hr : r=3 ∨ r=5) :
    Sealed (outsideM r) (((concreteArray b D).rowLine j).vLine) := by
  rintro ⟨x,y⟩ e
  change Exact _ (view x) (view y)
  have on := outerV j e
  have cost : charge (view x) (view y) = chainW (x,y) := by
    cases rowVArc j e with
    | empty => rfl
    | first k m | last k m => rw [actualJoint m];rfl
    | next k l m n _ => rw [actualJoint m,actualJoint n];rfl
  have allow : ∀ q, usable q (view y) := by
    intro u
    cases rowVArc j e with
    | empty | last => trivial
    | first k m => rw [actualJoint m];trivial
    | next k l m n _ => rw [actualJoint n];trivial
  have fromP (u : Mode b) (h : 3 ≤ u.2.val) :
      phi u (view x) = outerVal u.2 (outerEntry x) := by
    have hs : u.2=3 ∨ u.2=4 ∨ u.2=5 := by omega
    cases rowVArc j e with
    | empty | first =>
      rcases hs with f|f|f <;>
        simp [view,phi,raw,f,localPrice,outerEntry,priv,outerVal,leftEnd,rightOuter,Z,H,L]
    | next k l m n _ | last k m => rw [actualJoint m];rfl
  have target (u : Mode b) : phi u (view y) = outerVal u.2 (outerEntry y) := by
    cases rowVArc j e with
    | empty | last => rfl
    | first k m => rw [actualJoint m];rfl
    | next k l m n _ => rw [actualJoint n];rfl
  have small (u : Mode b) (h : u.2.val < 3) : 0 ≤ phi u (view x) := by
    cases rowVArc j e with
    | empty | first => exact (privPos j u.2 1).le
    | next k l m n _ | last k m =>
      rw [actualJoint m]
      simp [view,phi,raw,outerVal,show u.2 ≠ 3 by omega,show u.2 ≠ 4 by omega,show u.2 ≠ 5 by omega]
  obtain ⟨p,a,c,d⟩ := on
  refine ⟨⟨cost.symm ▸ p,fun u _ _ => ⟨allow _,?_⟩⟩,?_⟩
  · rw [cost,target]
    by_cases h : 3 ≤ u.2.val
    · rw [fromP u h]
      rcases (show u.2=3 ∨ u.2=4 ∨ u.2=5 by omega) with g|g|g <;> simp [outerVal,g] <;> omega
    · have z := small u (by omega)
      simp [outerVal,show u.2 ≠ 3 by omega,show u.2 ≠ 4 by omega,show u.2 ≠ 5 by omega];omega
  · have hi : 3 ≤ (outsideM (b:=b) r).2.val := by change 3 ≤ r.val;omega
    rw [cost,target,fromP _ hi]
    rcases hr with rfl|rfl <;> simp [outerVal,outsideM] <;> omega
#print axioms sealRowG
#print axioms sealRowV
end BitScale.Digits
