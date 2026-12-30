import RecursionEstimate
import MinorLP

namespace BitScale.Recursion
open Finset Real Matrix Minor
noncomputable section
theorem bigOfRound (step : ∀ b : ℕ, 10000000 ≤ log (b:ℝ) → (10:ℝ)^24 ≤ b →
    ∀ k p : ℕ, 0 < k → k ≤ p → ∀ perm d, Round b p k perm d) : BigMinors := by
  obtain ⟨b,P,hb,hp,pc,big,bb⟩ := scales
  exact theoremF1_of_phase P b (1/32000) hp hb (by norm_num)
    (phaseEstimate big bb pc hp (fun k p pk eq => step _ big bb k p pk
      (eq.symm ▸ Nat.le_mul_of_pos_left k hp)))


#print axioms bigOfRound
end
end BitScale.Recursion
