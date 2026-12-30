import OccLinear
import Exterior

namespace BitScale.Occ
open Finset Matrix Minor Rotation Shift
noncomputable section
variable {b p : ℕ}

def Step (S : RowSet b p) (n : ℕ)
    (W : Matrix (Blocks b p) (Blocks b p) ℂ)
    (Y : Bits → Matrix (Blocks b p) (Blocks b p) ℂ) : Prop :=
  (∀ v, ∀ x ∉ S, W x = Y v x) ∧
  ∀ f : (Blocks b p → ℂ) →ₗ[ℂ] ℂ,
    Pattern n 1 b (∑ i ∈ S, ‖f (W i)‖^2) (fun v => ∑ i ∈ S, ‖f (Y v i)‖^2) ∧
    ∀ v, (∑ i ∈ S, ‖f (W i)‖^2) ≤ (b:ℝ)^4 * ∑ i ∈ S, ‖f (Y v i)‖^2

theorem sliceOfRows (d : Shifts b p) (g : Groups p) (i : Signature b p) (K n : ℕ)
    (W : Matrix (Blocks b p) (Blocks b p) ℂ)
    (Y : Bits → Matrix (Blocks b p) (Blocks b p) ℂ)
    (h : Step (groupSet d g) n W Y) :
    Slice n (a i g) b (occupied W (occ d) K i)
      (fun v => occupied (Y v) (occ d) K i) := by
  apply mkSlice
  intro u t dis size
  rcases Nat.eq_zero_or_pos (a i g) with zero | pos
  · rw [zero]
    exact Or.inl ⟨rfl,fun v => zeroBlock _ _ _ _ _ dis (h.1 v)⟩
  · by_cases one : a i g = 1
    · rw [one] at size ⊢
      exact singlePattern _ _ _ _ _ size dis h.1 _ _ (fun f => (h.2 f).1)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,fun v =>
        exteriorBound W (Y v) _ u t _ _ size dis (h.1 v) (fun f => (h.2 f).2 v)⟩))

theorem viaRows (d : Shifts b p) (n : Groups p → ℕ)
    (A : Mask (Groups p) → Matrix (Blocks b p) (Blocks b p) ℂ)
    (bp : 0 < (b:ℝ)) (big : 10000000 ≤ Real.log b)
    (M : Family b p) (k : ℕ) (lam : Blocks b p → ℝ)
    (selected : Selected M k lam (A (fun _ => none)) (occ d)) (pos : ∀ j, 0 < Z k (M j))
    (steps : ∀ σ g, σ g = none → Step (groupSet d g) (n g) (A σ)
      (fun v => A (Function.update σ g (some v))))
    (l : List (Groups p)) (nd : l.Nodup) :
    (∑ j, Real.log (Z k (M j))) +
      (∑ t : Table b p k, prob M k t * (gain lam t - 4 * (collisions a (occ d (rows t)) l:ℝ) * Real.log b)) ≤
       draws n l (fun ω => Real.log (Z (k*b) (A ω))) (fun _ => none) :=
  recurse n a A (occ d) bp big M k lam selected pos
    (fun σ g h i => sliceOfRows d g i (k*b) (n g) _ _ (steps σ g h)) l nd

#print axioms sliceOfRows
#print axioms viaRows
end
end BitScale.Occ
