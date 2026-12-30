import ExteriorOrder
namespace BitScale.Occ
open Finset Matrix Minor
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Standard exterior-power norm inequality in fixed-column coordinates:
if B*B ≤ C A*A then the a-th compound satisfies the same order
with constant C^a. The fixed outside rows give a common alternating
form by contraction; no hypotheses from the path construction enter.
Reference: Bhatia, Matrix Analysis (Springer, 1997), Chapter I,
§I.5 on tensor products and antisymmetric tensor powers. -/
theorem compoundOrder (W Y : Matrix X X ℂ) (S u t : Finset X) (a : ℕ) (C : ℝ)
    (pos : 0 ≤ C) (size : u.card+a=t.card) (dis : Disjoint u S)
    (outside : ∀ x, x ∉ S → W x = Y x)
    (bound : ∀ f : (X → ℂ) →ₗ[ℂ] ℂ,
      ∑ i ∈ S, ‖f (W i)‖^2 ≤ C * ∑ i ∈ S, ‖f (Y i)‖^2) :
    block W S u t a ≤ C^a * block Y S u t a :=
  compoundBound W Y S u t a C pos size dis outside bound

theorem exteriorBound (W Y : Matrix X X ℂ) (S u t : Finset X) (a : ℕ) (b : ℝ)
    (size : u.card+a=t.card) (dis : Disjoint u S)
    (outside : ∀ x, x ∉ S → W x = Y x)
    (bound : ∀ f : (X → ℂ) →ₗ[ℂ] ℂ,
      ∑ i ∈ S, ‖f (W i)‖^2 ≤ b^4 * ∑ i ∈ S, ‖f (Y i)‖^2) :
    block W S u t a ≤ (b^2)^(2*a)*block Y S u t a := by
  rw [pow_mul,←pow_mul b 2 2,show 2*2=4 by decide]
  exact compoundOrder W Y S u t a _ (by positivity) size dis outside bound
#print axioms exteriorBound
end BitScale.Occ
