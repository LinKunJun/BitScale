import CrossListLayout
import FractionPrices

namespace BitScale.Digits
open Finset Fraction KleinSwap
variable {b : ℕ} {D : Finset ℕ}

inductive Along {I T : Type} [LinearOrder I] (s t : T) (joint : I → T) (ok : I → Prop) :
    T → T → Prop
 | empty : Along s t joint ok s t
 | first (i : I) : ok i → Along s t joint ok s (joint i)
 | next (i j : I) : ok i → ok j → i < j → Along s t joint ok (joint i) (joint j)
 | last (i : I) : ok i → Along s t joint ok (joint i) t

theorem linksAlong {I T : Type} [LinearOrder I] (s t : T) (joint : I → T) (ok : I → Prop)
    (l : List I) (sorted : l.SortedLT) (mem : ∀ i ∈ l, ok i)
    {x y : T} (e : (x,y) ∈ links s t (l.map joint)) : Along s t joint ok x y := by
  cases l with
  | nil =>
    have z : x=s ∧ y=t := by simpa [links] using e
    obtain ⟨rfl,rfl⟩ := z
    exact .empty
  | cons a l =>
    rw [List.map_cons,links,List.mem_cons] at e
    rcases e with z|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
      exact .first _ (mem _ (by simp))
    induction l generalizing a with
    | nil =>
      have z : x=joint a ∧ y=t := by simpa [links] using e
      obtain ⟨rfl,rfl⟩ := z
      exact .last a (mem _ (by simp))
    | cons c l ih =>
      rw [List.map_cons,links,List.mem_cons] at e
      obtain ⟨le,sort⟩ := List.sortedLT_cons.mp sorted
      rcases e with z|e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
        exact .next _ _ (mem _ (by simp)) (mem _ (by simp)) (le _ (by simp))
      exact ih c sort (fun i hi => mem _ (List.mem_cons_of_mem _ hi)) e

theorem rowGArc (j : Idx b) {x y : V b D} (e : (x,y) ∈ ((concreteArray b D).rowLine j).gLine) :
    Along (priv j 2) (rowTail D j false) (rowJoint D j) (fun k => (j,k) ∈ rowX b D) x y :=
  linksAlong _ _ _ _ _ (rowSorted _ j) (fun _ h => (rowMem _ _ _).mp h) e

theorem rowVArc (j : Idx b) {x y : V b D} (e : (x,y) ∈ ((concreteArray b D).rowLine j).vLine) :
    Along (priv j 1) (rowTail D j true) (fun k => rowJoint D k j) (fun k => (k,j) ∈ rowX b D) x y :=
  linksAlong _ _ _ _ _ (colSorted _ j) (fun _ h => (columnMem _ _ _).mp h) e

theorem cellGArc (j : Physical b) {x y : V b D} (e : (x,y) ∈ ((concreteArray b D).cellLine j).gLine) :
    Along (sig j 4) (cellTail D j false) (cellJoint D j) (fun k => (j,k) ∈ cellX b D) x y :=
  linksAlong _ _ _ _ _ (rowSorted _ j) (fun _ h => (rowMem _ _ _).mp h) e

theorem cellVArc (j : Physical b) {x y : V b D} (e : (x,y) ∈ ((concreteArray b D).cellLine j).vLine) :
    Along (sig j 1) (cellTail D j true) (fun k => cellJoint D k j) (fun k => (k,j) ∈ cellX b D) x y :=
  linksAlong _ _ _ _ _ (colSorted _ j) (fun _ h => (columnMem _ _ _).mp h) e

def cap (b : ℕ) : ℤ := 8+2*(M b:ℤ)
def clock (i j : ℕ) : ℤ := 4+i+j

def alt : V b D → ℤ
 | .inr (.inl u) => clock u.val.1 u.val.2
 | .inr (.inr (i,d)) => clock i.val (i.val+d.val)
 | .inl (.inr (.inr (.inr (.inl (_,k))))) => if k=1 then 1 else 0
 | .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))))))) => cap b
 | _ => 0

def chainW (e : Edge (V b D)) : ℤ := alt e.2 - alt e.1

def outerEntry : V b D → Entry
 | .inr (.inr (i,d)) => junction (scale (M b)) (levelH (M b) i.val) (levelL (M b) (i.val+d.val))
      (clock i.val (i.val+d.val))
 | .inl (.inr (.inr (.inr (.inl (i,k))))) =>
    if k=1 then leftEnd (scale (M b)) (levelL (M b) i.val)
    else rightOuter (scale (M b)) (levelH (M b) i.val)
 | .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i,r)))))))))))) =>
    if r then junction (scale (M b)) (scale (M b)) (levelL (M b) i.val) (cap b)
    else junction (scale (M b)) (levelH (M b) i.val) (scale (M b)) (cap b)
 | _ => origin 0

def innerEntry (i : Idx b) : V b D → Entry
 | .inr (.inl u) => junction (scale (M b)) (2*levelX (M b) i.val u.val.1)
      (levelX (M b) i.val u.val.2) (clock u.val.1 u.val.2)
 | .inl (.inr (.inr (.inr (.inr (.inr (.inl (j,r))))))) =>
    if r=1 then (cell (scale (M b)) (levelX (M b) i.val j.val)).v
    else (cell (scale (M b)) (levelX (M b) i.val j.val)).g
 | .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (j,r)))))))))))) =>
    if r then junction (scale (M b)) (scale (M b)) (levelX (M b) i.val j.val) (cap b)
    else junction (scale (M b)) (2*levelX (M b) i.val j.val) (scale (M b)) (cap b)
 | _ => origin 0

def pick3 (r : Fin 3) (a : Entry) : ℤ := if r=0 then a.A else if r=1 then a.B else a.C
def innerPhi (i : Idx b) (r : Fin 3) (x : V b D) := pick3 r (innerEntry i x)
def outerPhi (r : Fin 3) (x : V b D) := pick3 r (outerEntry x)
end BitScale.Digits
