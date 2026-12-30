import SamplingChoice
namespace BitScale.Sampling
open Finset KleinSwap Projected
variable {A D B C X V : Type} [AddCommGroup X] {Y : X → Prop}

-- The physical array is shared by every choice of role and hidden coordinates.
abbrev Setting (A D B C : Type) := (A ⊕ D) × B × C

def select (t : Setting A D B C) (x : X) (y : {y // Y y}) :
    Label A D B X C {y // Y y} :=
  match t.1 with
  | .inl r => .inl (r,t.2.1,x)
  | .inr l => .inr (l,(t.2.1,x),(t.2.2,y))

structure Packet (A D B C X V : Type) [AddCommGroup X] (Y : X → Prop) where
  G : V → V → Prop
  w : Edge V → ℤ
  pos : ∀ u v, G u v → 0 < w (u,v)
  L : Setting A D B C → X → V
  E : Setting A D B C → X → V
  li : ∀ t, Function.Injective (L t)
  ei : ∀ t, Function.Injective (E t)
  part : Setting A D B C → X → {y // Y y} → Route V
  win : ∀ t x y, Optimal G w (L t x) (E t (x+(y.val+y.val))) (part t x y)
  displacement : ∀ t x z p, Walk G (L t x) (E t z) p →
    ∃ a b, Y a ∧ Y b ∧ z = x+a+b

namespace Packet
variable (T : Packet A D B C X V Y)

def segment (t : Setting A D B C) (x : X) (y : {y // Y y}) : Request V :=
  ⟨T.L t x,T.E t (x+(y.val+y.val)),T.part t x y⟩

variable [Fintype A] [Fintype D] [Fintype B] [Fintype C] [Fintype X]
    [Fintype {y // Y y}]

def Heavy (d b : ℕ) := ∀ z, Fits T.G z b →
    ∃ bad : Label A D B X C {y // Y y} → Bool,
      epsilon A D d ≤ ∑ i ∈ univ.filter (fun i => bad i = true), probabilityMass i ∧
      ∀ t x y, Wins T.G z (T.segment t x y) → bad (select t x y) = false
end Packet
end BitScale.Sampling
