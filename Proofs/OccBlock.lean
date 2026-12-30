import OccMass
namespace BitScale.Occ
open Finset Real Matrix Rotation Minor
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X]

def block (A : Matrix X X ℂ) (S u t : Finset X) (a : ℕ) :=
  ∑ v ∈ S.powersetCard a, ‖minor A (u ∪ v) t‖^2

theorem blocknn (A : Matrix X X ℂ) (S u t : Finset X) (a : ℕ) :
    0 ≤ block A S u t a := sum_nonneg fun _ _ => sq_nonneg _

end
end BitScale.Occ
