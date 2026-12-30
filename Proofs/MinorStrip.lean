import AnalysisBounds
namespace BitScale.Minor
open Matrix Finset
noncomputable section
variable {q : ℕ}
def F (π : Equiv.Perm (Fin q)) (t d : ℕ) :=
  ((Finset.univ : Finset (Fin q)).filter fun j => j.val < t ∧ (π j).val < d).card
abbrev Grid (q : ℕ) := Fin (q+1) × Fin (2*q)
abbrev Square (q : ℕ) := Fin q × Fin q
def A (π : Equiv.Perm (Fin q)) : Matrix (Grid q) (Square q) ℂ :=
  Matrix.of fun p c => if p.2.val = c.2.val + F π p.1.val c.1.val then 1 else 0
def R (π : Equiv.Perm (Fin q)) : Matrix (Grid q) (Square q) ℂ :=
  Matrix.of fun p c => if h : 0 < c.1.val then
    A π p (⟨c.1.val-1,by omega⟩,c.2) - A π p c else 0
def phase (π : Equiv.Perm (Fin q)) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun t d => z^(F π (t.val+1) d.val) - z*z^(F π t.val d.val)
end
end BitScale.Minor
