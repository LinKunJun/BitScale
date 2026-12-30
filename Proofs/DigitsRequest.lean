import DigitsNodes
import FractionRoles
namespace BitScale.Digits
open Finset KleinSwap Fraction
variable {b : ℕ} {D : Finset ℕ}

def roots (i : Idx b) : Roots (V b D) := ⟨inner i 0, inner i 1,inner i 2⟩
def topRoots : Roots (V b D) := ⟨outer 0,outer 1,outer 2⟩
def nodes (i : Idx b) : RowNodes (V b D) := ⟨priv i 0,priv i 1,priv i 2,priv i 3⟩
def cols (j : Physical b) : ColNodes (V b D) :=
  ⟨sig j 0,sig j 1,sig j 2,sig j 3,sig j 4⟩

def link (D : Finset ℕ) (u v : ℕ) := u < v ∧ v-u ∈ D
def rowDirect (i : Idx b) (r : RowTag) :=
  directRow (roots (D:=D) i) topRoots (nodes i) (ref 0) (ref 1) (rowSink i) r
def cellDirect (i j : Idx b) (r : CellTag) :=
  directCell (roots (D:=D) i) (nodes i) (cols (phys i j)) (cellSink (key i j)) r

def rowChain : Fin 4 → RowTag := fun t => .inr (.inr t)
def cellChain : Fin 4 → CellTag := fun t => .inr (.inr (.inr t))

structure Lines (V : Type) where
  gLine : Route V
  vLine : Route V
  gEnd : V
  vEnd : V

def chainPath {U : Type} (L : Lines U) (r : Roots U) (g v z : U) (i : Fin 4) : Route U :=
  match i with
  | 0 => (r.A,g)::L.gLine
  | 1 => (r.B,z)::(z,g)::L.gLine
  | 2 => (r.A,v)::L.vLine
  | 3 => (r.C,v)::L.vLine

def chainEnd {U : Type} (L : Lines U) (i : Fin 4) :=
  if i.val < 2 then L.gEnd else L.vEnd

def RowPlan (i : Idx b) (L : Lines (V b D)) (r : RowTag) : Route (V b D) × V b D :=
  match r with
  | .inr (.inr j) => (chainPath L topRoots (nodes i).r (nodes i).l (ref 0) j,chainEnd L j)
  | _ => let x := rowDirect (D:=D) i r; (Two x.1 x.2.1 x.2.2,x.2.2)

def CellPlan (i j : Idx b) (L : Lines (V b D)) (r : CellTag) : Route (V b D) × V b D :=
  match r with
  | .inr (.inr (.inr a)) =>
    (chainPath L (roots i) (cols (phys i j)).g (cols (phys i j)).v (nodes i).z a,chainEnd L a)
  | _ => let x := cellDirect (D:=D) i j r; (Two x.1 x.2.1 x.2.2,x.2.2)

def rowSource (i : Idx b) (r : RowTag) : V b D :=
  rootSix (roots i) topRoots (rowStart r)
def cellSource (i : Idx b) (r : CellTag) : V b D :=
  rootAt (roots i) (cellStart r)

structure Array (b : ℕ) (D : Finset ℕ) where
  rowLine : Idx b → Lines (V b D)
  cellLine : Physical b → Lines (V b D)

def Array.row (A : Array b D) (i : Idx b) (r : RowTag) := RowPlan i (A.rowLine i) r
def Array.cell (A : Array b D) (i j : Idx b) (r : CellTag) :=
  CellPlan i j (A.cellLine (phys i j)) r

def source (x : Tag b) : V b D := start rowStart cellStart x
def requests (A : Array b D) (x : Tag b) : Route (V b D) :=
  match x.2.2 with
  | .inl r =>
    let y := A.row x.1 r
    [(source x,rowSource x.1 r)] ++ y.1 ++ [(y.2,terminal x)]
  | .inr r =>
    let y := A.cell x.1 x.2.1 r
    y.1 ++ [(y.2,terminal x)]

def Incides {T : Type} (G : T → T → Prop) (L R : Lines T) (g v : T) :=
  ∃ t p q a c, Walk G g t p ∧ Walk G v t q ∧
    Walk G t L.gEnd a ∧ Walk G t R.vEnd c ∧
    L.gLine = p ++ a ∧ R.vLine = q ++ c

structure Layout (A : Array b D) (G : V b D → V b D → Prop) : Prop where
  direct : ∀ i v, v = (nodes i).o ∨ v = (nodes i).r →
    G (roots i).A v ∧ G (roots i).C v
  prefixArc : ∀ i j r, G (source (rt i r j)) (rowSource i r)
  rowWalk : ∀ i r, Walk G (rowSource i r) (A.row i r).2 (A.row i r).1
  rowArc : ∀ i j r, G (A.row i r).2 (terminal (rt i r j))
  cellWalk : ∀ i j r, Walk G (cellSource i r) (A.cell i j r).2 (A.cell i j r).1
  cellArc : ∀ i j r, G (A.cell i j r).2 (terminal (ct i j r))
  innerLines : ∀ j k : Physical b, (j.val,k.val) ∈ crossings (2^b) b D →
    Incides G (A.cellLine j) (A.cellLine k) (cols j).g (cols k).v
  outerLines : ∀ i j : Idx b, link D i.val j.val →
    Incides G (A.rowLine i) (A.rowLine j) (nodes i).r (nodes j).l

theorem startEq (i : Idx b) (r : CellTag) :
    inner (D:=D) i (cellStart r) = cellSource i r := by
  unfold cellSource
  generalize cellStart r = j
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl|rfl|rfl <;> rfl

variable {A : Array b D} {G : V b D → V b D → Prop} {w : Edge (V b D) → ℤ}

theorem legal (h : Layout A G) (x : Tag b) :
    Walk G (source x) (terminal x) (requests A x) := by
  rcases x with ⟨i,j,r|r⟩
  · exact ((Walk.step (h.prefixArc i j r) (Walk.nil _)).join (h.rowWalk i r)).join
      (.step (h.rowArc i j r) (.nil _))
  · have a := h.cellWalk i j r
    rw [← startEq] at a
    exact a.join (.step (h.cellArc i j r) (.nil _))

def rowWon (A : Array b D) (G : V b D → V b D → Prop) (w : Edge (V b D) → ℤ)
    (i : Idx b) (r : RowTag) := Optimal G w (rowSource i r) (A.row i r).2 (A.row i r).1

def cellWon (A : Array b D) (G : V b D → V b D → Prop) (w : Edge (V b D) → ℤ)
    (i j : Idx b) (r : CellTag) := Optimal G w (cellSource i r) (A.cell i j r).2 (A.cell i j r).1

theorem peelRow (h : Layout A G) (i j : Idx b) (r : RowTag)
    (hit : Optimal G w (source (rt i r j)) (terminal (rt i r j)) (requests A (rt i r j))) :
    rowWon A G w i r :=
  throughPrefix (.step (h.prefixArc i j r) (.nil _)) (h.rowWalk i r)
    (.step (h.rowArc i j r) (.nil _)) hit

theorem peelCell (h : Layout A G) (i j : Idx b) (r : CellTag)
    (hit : Optimal G w (source (ct i j r)) (terminal (ct i j r)) (requests A (ct i j r))) :
    cellWon A G w i j r := by
  have eq : source (D:=D) (ct i j r) = cellSource i r := startEq i r
  rw [eq] at hit
  exact throughPrefix (.nil _) (h.cellWalk i j r) (.step (h.cellArc i j r) (.nil _)) hit

theorem hitRow (i : Idx b) (r : RowTag) (win : rowWon A G w i r) :
    RowHit G w (roots i) topRoots (nodes i) (ref 0) (ref 1) (rowSink i) r := by
  rcases r with i'|x|j
  · apply expandRow
    cases i' <;> exact win
  · apply expandRow
    obtain ⟨e,q,z⟩ := x
    rcases finSeven e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases q <;> exact win
  · trivial

theorem hitCell (i j : Idx b) (r : CellTag) (win : cellWon A G w i j r) :
    CellHit G w (roots i) (nodes i) (cols (phys i j)) (cellSink (key i j)) r := by
  rcases r with ⟨d,u,v⟩|⟨a,b'⟩|⟨p,q⟩|z
  · apply expandCell
    rcases finSeven d with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases u <;> exact win
  · apply expandCell
    have e : a=0 ∨ a=1 ∨ a=2 := by omega
    rcases e with rfl|rfl|rfl <;> exact win
  · apply expandCell
    cases p <;> cases q <;> exact win
  · trivial
end BitScale.Digits
