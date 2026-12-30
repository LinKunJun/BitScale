import NearTotalRow
import NearTotalCell
namespace BitScale.Digits
open Fraction KleinSwap
variable {b : ℕ} {D : Finset ℕ}
def witness (t : Tag b) : Mode b :=
  match t.2.2 with
  | .inl r => outsideM (rowStart r)
  | .inr r => insideM t.1 (cellStart r)
theorem starts (t : Tag b) : validM (witness t) ∧ usable (witness t) (view (source (D:=D) t)) := by
  rcases t with ⟨i,j,r|r⟩
  · exact ⟨.inl rfl,rfl⟩
  · exact ⟨.inr (cellStart r).isLt,rfl,.inr rfl⟩

theorem allSealed (t : Tag b) : Sealed (witness t) (requests (concreteArray b D) t) := by
  rcases t with ⟨i,j,r|r⟩
  · exact joinSeal (joinSeal (endSeal (prefixPrice i j r)) (rowSeal i r)) (endSeal (rowLast i j r _))
  · exact joinSeal (cellSeal i j r) (endSeal (cellLast i j r _))

theorem safeGraph {x y : V b D} (g : actualGraph b D x y) : Safe (view x) (view y) := by
  rcases g with ⟨i,h,t⟩|⟨r,m⟩
  · rcases h with rfl|rfl <;> rcases t with rfl|rfl
    · exact (personal i 0 0 (by simp) (insideM i 0) rfl).1
    · exact (personal i 0 2 (by simp) (insideM i 0) rfl).1
    · exact (personal i 2 0 (by simp) (insideM i 2) rfl).1
    · exact (personal i 2 2 (by simp) (insideM i 2) rfl).1
  · exact (allSealed r (x,y) m).1

theorem certificate (q : Mode b) (v : validM q) {x y : V b D} {p}
    (w : Walk (actualGraph b D) x y p) (h : usable q (view x)) :
    phi q (view y) ≤ phi q (view x) + cost price p ∧
      (Sealed q p → phi q (view y) = phi q (view x) + cost price p) := by
  induction w with
  | nil => simp [cost]
  | @step x y z p e _ ih =>
    obtain ⟨a,l⟩ := (safeGraph e).2 q v h
    obtain ⟨b,t⟩ := ih a
    change phi q (view y) ≤ phi q (view x)+price (x,y) at l
    simp only [cost,List.map_cons,List.sum_cons] at *
    refine ⟨by omega,fun s => ?_⟩
    have f : phi q (view y) = phi q (view x)+price (x,y) := (s (x,y) (by simp)).2
    have u := t (fun e m => s e (List.mem_cons_of_mem _ m))
    omega

theorem joint (b : ℕ) (D : Finset ℕ) :
    (∀ x y, actualGraph b D x y → 0 < price (x,y)) ∧
    ∀ t, Optimal (actualGraph b D) price (source t) (terminal t) (requests (concreteArray b D) t) := by
  refine ⟨fun _ _ e => (safeGraph e).1,fun t => ?_⟩
  obtain ⟨v,u⟩ := starts (D:=D) t
  have w := legal (actualLayout b D) t
  have a := (certificate _ v w u).2 (allSealed t)
  refine ⟨w,fun p e => ?_⟩
  have z := (certificate _ v e u).1
  omega
#print axioms joint
end BitScale.Digits
