import NearPrices
namespace BitScale.Digits
open Fraction KleinSwap
variable {b : ℕ} {D : Finset ℕ}
noncomputable section
def usable (q : Mode b) : Point b → Prop
  | .pre _ r => q = outsideM r
  | .inner i r => q.2 = ir r ∧ (q.1 = none ∨ q.1 = some i)
  | .outer r => q = outsideM (er r)
  | .priv i a => (q.1 = none ∨ q.1 = some i) ∧ (a=3 → q.2≠0)
  | .ref s => q.1 = none ∧ 3 ≤ q.2.val ∧ (s=0 → q.2≠3)
  | .sig j _ => ∀ i, q.1 = some i → ∃ u, phys i u = j
  | _ => True

def innerVal (i : Idx b) (r : Fin 6) (a : Entry) :=
  if r=0 then a.A else if r=1 then a.B else a.C
def outerVal (r : Fin 6) (a : Entry) :=
  if r=3 then a.A else if r=4 then a.B else if r=5 then a.C else 0

def raw (q : Mode b) : Point b → ℤ
  | .pre .. => -1
  | .priv i a => localPrice i q.2 a
  | .ref s => if s=0 then Z b/2 else Z b
  | .sig j a => match q.1 with
    | none => 0
    | some i => colPrice i q.2 j a
  | .rowSink _ d => if q.1 = none then rowValue b q.2 d else 0
  | .cellSink s d => sinkVal q s d
  | .outX u v => outerVal q.2 (junction (Z b) (levelH (M b) u) (levelL (M b) v) (clock u v))
  | .rowTail i t => outerVal q.2 (if t then junction (Z b) (Z b) (L i) (cap b)
      else junction (Z b) (H i) (Z b) (cap b))
  | .inX u v => match q.1 with
    | none => 0
    | some i => innerVal i q.2 (junction (Z b) (2*levelX (M b) i.val u) (levelX (M b) i.val v) (clock u v))
  | .cellTail j t => match q.1 with
    | none => 0
    | some i => innerVal i q.2 (if t then junction (Z b) (Z b) (X i j) (cap b)
         else junction (Z b) (2*X i j) (Z b) (cap b))
  | _ => 0

def cellBefore (s : Key b) : CellTag → Point b
  | .inl (d,_) => .cellSink s ⟨d.val,by omega⟩
  | .inr (.inl _) => .cellSink s 7
  | .inr (.inr (.inl (p,_))) => .cellSink s (if p then 9 else 8)
  | .inr (.inr (.inr r)) => .cellTail ⟨s.val % M b,Nat.mod_lt _ (mp b)⟩ (decide (2 ≤ r.val))
def rowBefore (i : Idx b) : RowTag → Point b
  | .inl p => .priv i (if p then 0 else 1)
  | .inr (.inl (d,_)) => .rowSink i d
  | .inr (.inr r) => .rowTail i (decide (2 ≤ r.val))
def phi (q : Mode b) : Point b → ℤ
  | .rowEnd i r => raw q (rowBefore i r)+1
  | .cellEnd s r => raw q (cellBefore s r)+1
  | v => raw q v

def validM (q : Mode b) := q.1 = none ∨ q.2.val < 3
def Safe (x y : Point b) := 0 < charge x y ∧
  ∀ q : Mode b, validM q → usable q x → usable q y ∧ phi q y ≤ phi q x + charge x y
def Exact (q : Mode b) (x y : Point b) := Safe x y ∧ phi q y = phi q x + charge x y
def Sealed (q : Mode b) (p : Route (V b D)) :=
  ∀ e ∈ p, Exact q (view e.1) (view e.2)
theorem consSeal {q : Mode b} {x y : V b D} {p} (h : Exact q (view x) (view y)) (t : Sealed q p) :
    Sealed q ((x,y)::p) := by
  intro e he;rcases List.mem_cons.mp he with rfl|u;exact h;exact t _ u
theorem endSeal {q : Mode b} {x y : V b D} (h : Exact q (view x) (view y)) :
    Sealed q [(x,y)] := consSeal h (by simp [Sealed])
theorem joinSeal {q : Mode b} {p t : Route (V b D)} (l : Sealed q p) (r : Sealed q t) :
    Sealed q (p++t) := by
  intro e he;exact (List.mem_append.mp he).elim (l e) (r e)
theorem rSix (r : Fin 6) : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
theorem rThree (r : Fin 3) : r=0 ∨ r=1 ∨ r=2 := by omega
theorem rFour (r : Fin 4) : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
theorem rFive (r : Fin 5) : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
end
end BitScale.Digits
