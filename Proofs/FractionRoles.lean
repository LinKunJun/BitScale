import FractionCodec
namespace BitScale.Fraction
open KleinSwap
variable {V : Type}

def rootSix (r a : Roots V) : Fin 6 → V
  | 0 => r.A
  | 1 => r.B
  | 2 => r.C
  | 3 => a.A
  | 4 => a.B
  | 5 => a.C

def directRow (r a : Roots V) (t : RowNodes V) (z b : V) (ξ : Fin 7 → V) :
    RowRole → V × V × V
  | .inl false => (r.A,t.o,t.l)
  | .inl true => (r.C,t.l,t.o)
  | .inr (.inl (d,i,j)) =>
      let q := rowFour r a t z b d
      (choose i q.u q.v,choose j q.x q.y,ξ d)
  | .inr (.inr i) => (if i=0 ∨ i=2 then a.A else if i=1 then a.B else a.C,t.o,t.l)

def directCell (r : Roots V) (t : RowNodes V) (u : ColNodes V) (ξ : Fin 10 → V) :
    CellRole → V × V × V
  | .inl (d,i,j) =>
      let q := cellFour r u d
      (choose i q.u q.v,choose j q.x q.y,ξ ⟨d.val,by omega⟩)
  | .inr (.inl (i,j)) => (rootAt r i,choose j u.o t.o,ξ 7)
  | .inr (.inr (.inl (false,i))) => (choose i r.A r.C,choose i t.l u.v,ξ 8)
  | .inr (.inr (.inl (true,i))) => (choose i r.A r.C,choose i u.v t.r,ξ 9)
  | .inr (.inr (.inr i)) => (if i=0 ∨ i=2 then r.A else if i=1 then r.B else r.C,u.o,u.v)

def rowStart (x : RowRole) : Fin 6 :=
  (directRow ⟨0,1,2⟩ ⟨3,4,5⟩ ⟨0,0,0,0⟩ 0 0 (fun _ => 0) x).1
def cellStart (x : CellRole) : Fin 3 :=
  (directCell ⟨0,1,2⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0,0⟩ (fun _ => 0) x).1

def rowMid (r a : Roots V) (t : RowNodes V) (z b : V) (ξ : Fin 7 → V) (l : RowRole) :=
  (directRow r a t z b ξ l).2.1
def rowEnd (r a : Roots V) (t : RowNodes V) (z b : V) (ξ : Fin 7 → V) (l : RowRole) :=
  (directRow r a t z b ξ l).2.2
def cellMid (r : Roots V) (t : RowNodes V) (u : ColNodes V) (ξ : Fin 10 → V) (l : CellRole) :=
  (directCell r t u ξ l).2.1
def cellEnd (r : Roots V) (t : RowNodes V) (u : ColNodes V) (ξ : Fin 10 → V) (l : CellRole) :=
  (directCell r t u ξ l).2.2

theorem finSeven (d : Fin 7) :
    d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega

theorem expandRow {G : V → V → Prop} {w : Edge V → ℤ} (r a : Roots V)
    (t : RowNodes V) (z b : V) (ξ : Fin 7 → V) (l : RowRole)
    (h : wins G w (rootSix r a (rowStart l)) (rowMid r a t z b ξ l) (rowEnd r a t z b ξ l)) :
    RowHit G w r a t z b ξ l := by
  rcases l with i|⟨⟨d,i,j⟩⟩|k
  · cases i <;> exact h
  · rcases finSeven d with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases i <;> exact h
  · trivial

theorem expandCell {G : V → V → Prop} {w : Edge V → ℤ} (r : Roots V)
    (t : RowNodes V) (u : ColNodes V) (ξ : Fin 10 → V) (l : CellRole)
    (h : wins G w (rootAt r (cellStart l)) (cellMid r t u ξ l) (cellEnd r t u ξ l)) :
    CellHit G w r t u ξ l := by
  rcases l with ⟨d,i,j⟩|⟨⟨k,x⟩⟩|⟨⟨p,q⟩⟩|m
  · rcases finSeven d with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases i <;> exact h
  · have e : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases e with rfl|rfl|rfl <;> exact h
  · cases p <;> cases q <;> exact h
  · trivial

#print axioms expandRow
#print axioms expandCell
end BitScale.Fraction
