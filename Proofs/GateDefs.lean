import WidthProfile

namespace BitScale.Width
open Finset KleinSwap
variable {V : Type}

/-- A rooted binary presentation of a tree decomposition. Each child
includes the parent bag. Duplicating that bag at the top of a child
introduces no new vertices in its interior. The two child sides only
overlap at the central bag Q. -/
inductive Pieces (G : V → V → Prop) (w : ℕ) [DecidableEq V] :
    Finset V → Finset V → Prop
| leaf (P : Finset V) : Pieces G w P P
| join (P Q L R : Finset V)
    (small : Q.card ≤ w)
    (ql : Q ⊆ L) (qr : Q ⊆ R)
    (pl : P ∩ L ⊆ Q) (pr : P ∩ R ⊆ Q) (lr : L ∩ R ⊆ Q)
    (cut : ∀ x ∈ P ∪ L ∪ R, ∀ y ∈ P ∪ L ∪ R, G x y →
       (x ∈ P ∧ y ∈ P) ∨ (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R))
    (left : Pieces G w Q L) (right : Pieces G w Q R) :
    Pieces G w P (P ∪ L ∪ R)

def HasWidth [Fintype V] [DecidableEq V] (G : V → V → Prop) (t : ℕ) :=
  Pieces G (t+1) ∅ univ

structure GateCover (G : V → V → Prop) (s : ℕ) (gates : Finset V)
    (D : Finset (V × V)) : Prop where
  direct : ∀ x y, G x y → x ∈ gates → y ∈ gates → (x,y) ∈ D
  localize : ∀ x, x ∉ gates → ∃ U B : Finset V, x ∈ U ∧ U.card < s ∧
    (∀ y ∈ U, y ∉ gates) ∧ B ⊆ gates ∧
    (∀ y ∈ U, ∀ z, G y z ∨ G z y → z ∈ U ∨ z ∈ B) ∧
    ∀ y ∈ B, ∀ z ∈ B, (y,z) ∈ D

end BitScale.Width
