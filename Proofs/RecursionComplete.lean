import RecursionF1
import BlockTriRound

namespace BitScale.Minor
open Recursion Real

theorem phaseBound {b P : ℕ} (big : 10000000 ≤ log (b:ℝ))
    (bb : (10:ℝ)^24 ≤ b) (pc : 256000*b ≤ P) (hp : 0 < P) :
    PhaseEstimate P b (1/32000) :=
  phaseEstimate big bb pc hp (fun _ _ _ _ perm d => roundVerified perm d big)

theorem theoremF1 : BigMinors :=
  bigOfRound (fun _ big _ _ _ _ _ perm d => roundVerified perm d big)

#print axioms phaseBound
#print axioms theoremF1
end BitScale.Minor
