import NearOuter
import NearAll
namespace BitScale.Digits
open KleinSwap Finset Fraction
variable {b : ℕ} {D : Finset ℕ}
inductive Point (b : ℕ)
 | inner : Idx b → Fin 3 → Point b
 | outer : Fin 3 → Point b
 | pre : Idx b → Fin 6 → Point b
 | priv : Idx b → Fin 4 → Point b
 | ref : Fin 2 → Point b
 | sig : Physical b → Fin 5 → Point b
 | rowSink : Idx b → Fin 7 → Point b
 | cellSink : Key b → Fin 10 → Point b
 | rowEnd : Idx b → RowTag → Point b
 | cellEnd : Key b → CellTag → Point b
 | rowTail : Idx b → Bool → Point b
 | cellTail : Physical b → Bool → Point b
 | outX : ℕ → ℕ → Point b
 | inX : ℕ → ℕ → Point b

def view : V b D → Point b
 | .inr (.inl w) => .inX w.val.1 w.val.2
 | .inr (.inr (i,k)) => .outX i.val (i.val+k.val)
 | .inl (.inl (j,r)) => .inner j r
 | .inl (.inr (.inl r)) => .outer r
 | .inl (.inr (.inr (.inl (j,r)))) => .pre j r
 | .inl (.inr (.inr (.inr (.inl (j,r))))) => .priv j r
 | .inl (.inr (.inr (.inr (.inr (.inl r))))) => .ref r
 | .inl (.inr (.inr (.inr (.inr (.inr (.inl (j,r))))))) => .sig j r
 | .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j,r)))))))) => .rowSink j r
 | .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j,r))))))))) => .cellSink j r
 | .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j,r)))))))))) => .rowEnd j r
 | .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j,r))))))))))) => .cellEnd j r
 | .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j,r)))))))))))) => .rowTail j r
 | .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((j,r))))))))))))) => .cellTail j r
@[simp] theorem see0 (j : Idx b)(r : Fin 3) : view (inner (b:=b) (D:=D) j r) = .inner j r := rfl
@[simp] theorem see1 (r : Fin 3) : view (outer (b:=b) (D:=D) r) = .outer r := rfl
@[simp] theorem see2 (j : Idx b)(r : Fin 6) : view (pre (b:=b) (D:=D) j r) = .pre j r := rfl
@[simp] theorem see3 (j : Idx b)(r : Fin 4) : view (priv (b:=b) (D:=D) j r) = .priv j r := rfl
@[simp] theorem see4 (r : Fin 2) : view (ref (b:=b) (D:=D) r) = .ref r := rfl
@[simp] theorem see5 (j : Physical b)(r : Fin 5) : view (sig (b:=b) (D:=D) j r) = .sig j r := rfl
@[simp] theorem see6 (j : Idx b)(r : Fin 7) : view (rowSink (b:=b) (D:=D) j r) = .rowSink j r := rfl
@[simp] theorem see7 (j : Key b)(r : Fin 10) : view (cellSink (b:=b) (D:=D) j r) = .cellSink j r := rfl
@[simp] theorem see8 (j : Idx b)(r : RowTag) : view (rowEnd (b:=b) (D:=D) j r) = .rowEnd j r := rfl
@[simp] theorem see9 (j : Key b)(r : CellTag) : view (cellEnd (b:=b) (D:=D) j r) = .cellEnd j r := rfl
@[simp] theorem see10 (j : Idx b)(r : Bool) : view (rowTail D j r) = .rowTail j r := rfl
@[simp] theorem see11 (j : Physical b)(r : Bool) : view (cellTail D j r) = .cellTail j r := rfl
end BitScale.Digits
