import MinorCore
import MinorStrip

namespace BitScale.Minor
open Matrix Finset Real
noncomputable section
variable {b p k : ℕ}

abbrev Selection (p k : ℕ) := {s : Finset (Fin p) // s.card = k}
abbrev Pick (p k : ℕ) := Selection p k × Selection p k
abbrev Table (b p k : ℕ) := Fin b → Pick p k
abbrev Blocks (b p : ℕ) := Fin p × Fin b
abbrev Family (b p : ℕ) := Fin b → Matrix (Fin p) (Fin p) ℂ

def selectionMass (M : Family b p) (t : Table b p k) : ℝ :=
  ∏ j, ‖minor (M j) (t j).1.val (t j).2.val‖^2

def gain (l : Blocks b p → ℝ) (t : Table b p k) : ℝ :=
  ∑ j, ∑ i ∈ (t j).1.val, log (l (i,j))

def assemble (r : Fin b → Selection p k) : Finset (Blocks b p) :=
  univ.filter fun x => x.1 ∈ (r x.2).val

def rows (t : Table b p k) := assemble (fun j => (t j).1)
def cols (t : Table b p k) := assemble (fun j => (t j).2)

def occupied {I : Type} [DecidableEq I] (W : Matrix (Blocks b p) (Blocks b p) ℂ)
    (occ : Finset (Blocks b p) → I) (K : ℕ) (i : I) :=
  ∑ s : Finset (Blocks b p), ∑ t : Finset (Blocks b p),
    if occ s = i ∧ t.card = K then ‖minor W s t‖^2 else 0

end
end BitScale.Minor
