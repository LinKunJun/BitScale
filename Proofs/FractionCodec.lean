import FractionNear

namespace BitScale.Fraction
open KleinSwap
variable {V : Type}
abbrev RowRole := Bool ⊕ (Fin 7 × Bool × Bool) ⊕ Fin 4
abbrev CellRole := (Fin 7 × Bool × Bool) ⊕ (Fin 3 × Bool) ⊕ (Bool × Bool) ⊕ Fin 4

def choose (i : Bool) (a b : V) := if i then b else a

structure Four (V : Type) where
  u : V
  v : V
  x : V
  y : V

def rowFour (r a : Roots V) (t : RowNodes V) (z b : V) : Fin 7 → Four V
  | 0 => ⟨r.B,r.C,t.z,t.o⟩
  | 1 => ⟨r.A,a.A,t.o,t.l⟩
  | 2 => ⟨r.C,a.C,t.o,t.l⟩
  | 3 => ⟨a.B,a.C,z,t.o⟩
  | 4 => ⟨r.A,a.A,t.o,t.r⟩
  | 5 => ⟨r.C,a.B,t.o,t.r⟩
  | 6 => ⟨a.A,a.C,b,t.o⟩

def cellFour (r : Roots V) (u : ColNodes V) : Fin 7 → Four V
  | 0 => ⟨r.A,r.B,u.v,u.o⟩
  | 1 => ⟨r.A,r.C,u.e,u.v⟩
  | 2 => ⟨r.B,r.C,u.e,u.o⟩
  | 3 => ⟨r.A,r.B,u.f,u.e⟩
  | 4 => ⟨r.B,r.C,u.f,u.v⟩
  | 5 => ⟨r.A,r.C,u.g,u.f⟩
  | 6 => ⟨r.B,r.C,u.g,u.o⟩

def rootAt (r : Roots V) : Fin 3 → V
  | 0 => r.A
  | 1 => r.B
  | 2 => r.C

def Four.hit (G : V → V → Prop) (w : Edge V → ℤ) (q : Four V) (endpt : V) (i j : Bool) :=
  wins G w (choose i q.u q.v) (choose j q.x q.y) endpt

def RowHit (G : V → V → Prop) (w : Edge V → ℤ) (r a : Roots V) (t : RowNodes V)
    (z b : V) (ξ : Fin 7 → V) : RowRole → Prop
  | .inl false => wins G w r.A t.o t.l
  | .inl true => wins G w r.C t.l t.o
  | .inr (.inl (d,i,j)) => Four.hit G w (rowFour r a t z b d) (ξ d) i j
  | .inr (.inr _) => True

def CellHit (G : V → V → Prop) (w : Edge V → ℤ) (r : Roots V) (t : RowNodes V)
    (u : ColNodes V) (ξ : Fin 10 → V) : CellRole → Prop
  | .inl (d,i,j) => Four.hit G w (cellFour r u d) (ξ ⟨d.val,by omega⟩) i j
  | .inr (.inl (i,j)) => wins G w (rootAt r i) (choose j u.o t.o) (ξ 7)
  | .inr (.inr (.inl (false,i))) => wins G w (choose i r.A r.C) (choose i t.l u.v) (ξ 8)
  | .inr (.inr (.inl (true,i))) => wins G w (choose i r.A r.C) (choose i u.v t.r) (ξ 9)
  | .inr (.inr (.inr _)) => True

theorem counts : Fintype.card RowRole = 34 ∧ Fintype.card CellRole = 42 := by
  simp [CellRole,RowRole,Fintype.card_sum,Fintype.card_prod]

theorem Four.decode {G : V → V → Prop} {w : Edge V → ℤ} (q : Four V) (endpt : V)
    (all : ∀ i j, Four.hit G w q endpt i j) :
    equalSink G w q.u q.v q.x q.y :=
  ⟨endpt,all false false,all false true,all true false,all true true⟩

variable {G : V → V → Prop} {w : Edge V → ℤ} {r a : Roots V} {t : RowNodes V}
theorem decodeRow {z b : V} {ξ : Fin 7 → V} (all : ∀ l, RowHit G w r a t z b ξ l)
    (arcs : ∀ v, v = t.o ∨ v = t.r → G r.A v ∧ r.A ≠ v ∧ G r.C v ∧ r.C ≠ v) :
    rowRequests G w r t ∧ nearSync G w r a t z b := by
  have h (d : Fin 7) := Four.decode (G:=G) (w:=w) (rowFour r a t z b d) (ξ d)
    (fun i j => all (.inr (.inl (d,i,j))))
  exact ⟨⟨all (.inl false),all (.inl true),h 0,arcs⟩,h 1,h 2,h 3,h 4,h 5,.inr (h 6)⟩

theorem decodeCell {u : ColNodes V} {ξ : Fin 10 → V} (all : ∀ l, CellHit G w r t u ξ l) :
    cellRequests G w r t u := by
  have h (d : Fin 7) := Four.decode (G:=G) (w:=w) (cellFour r u d) (ξ ⟨d.val,by omega⟩)
    (fun i j => all (.inl (d,i,j)))
  have com := commonOrigin (G:=G) (w:=w) r u.o t.o (ξ 7)
    (all (.inr (.inl (0,false)))) (all (.inr (.inl (0,true))))
    (all (.inr (.inl (1,false)))) (all (.inr (.inl (1,true))))
    (all (.inr (.inl (2,false)))) (all (.inr (.inl (2,true))))
  have lim (a b : Bool) := all (.inr (.inr (.inl (a,b))))
  exact ⟨h 0,h 1,h 2,h 3,h 4,h 5,h 6,com.1,com.2,
    ⟨ξ 8,lim false false,lim false true⟩,⟨ξ 9,lim true false,lim true true⟩⟩
#print axioms decodeRow
#print axioms decodeCell
end BitScale.Fraction
