import BoundaryMain
import VirtualCover
import PlanarSepDisk
namespace Boundary
open KleinSwap BitScale Finset
variable {V : Type} [Fintype V] {G : V → V → Prop} {src : ℕ → V} {n : ℕ}

/-- The disk is represented in rectangular coordinates with the two
disjoint source/sink arcs on the lower and upper sides. The sole external
topological input is the classical two-dimensional Poincaré–Miranda theorem.
The empty graph needs no enumeration or nonzero prices. -/
theorem theorem32 [DecidableRel G] (pm : Disk.Miranda) (draw : Disk.Drawing G src n)
    (rank : V → ℕ) (top : ∀ x y, G x y → rank x < rank y)
    (roots : ∀ x, (∀ y, ¬ G y x) → ∃ i ≤ n, src i = x)
    (H : V → V → Route V → Prop)
    (valid : ∀ s t p, H s t p → Walk G s t p ∧ (∀ y, ¬G y s)) :
    (∀ w : Edge V → ℝ, (∀ x y, G x y → 0 < w (x,y)) →
      ∃ z : Edge V → ℤ, (∀ u v, G u v → 1 ≤ z (u,v) ∧
       z (u,v) ≤ ((univ.filter (fun e : Edge V => G e.1 e.2)).card:ℤ)) ∧
       ∀ s, (∀ y, ¬G y s) → ∀ t p, Optimal G w s t p ↔ Optimal G z s t p) ∧
    (∀ w : Edge V → ℝ, Inside G H w ↔ SpanBinary G H w) ∧
    (∀ w : Edge V → ℤ, Inside G H w ↔ SpanBinary G H w) := by
  have alt := Disk.boundary pm draw
  have cover := sourceCover G src n rank top roots
  have req (s t p) (h : H s t p) : Walk G s t p ∧ ∃ i ≤ n, src i = s :=
    ⟨(valid s t p h).1,roots s (valid s t p h).2⟩
  refine ⟨?_,cone alt rank top cover H req,cone alt rank top cover H req⟩
  intro w pos
  obtain ⟨z,b,h⟩ := peak alt rank top cover w pos
  refine ⟨z,b,?_⟩
  intro s hs
  obtain ⟨i,hi,rfl⟩ := roots s hs
  exact h i hi
#print axioms theorem32
end Boundary
