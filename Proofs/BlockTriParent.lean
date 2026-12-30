import BlockTriMinor
namespace BitScale.Minor
open Matrix Real Finset
noncomputable section
variable {b p : ℕ}

abbrev Order (b p : ℕ) := Blocks b p ≃ Fin (b*p)
abbrev Children (b p : ℕ) := Fin b → Equiv.Perm (Fin p)
def col : Order b p := (Equiv.prodComm (Fin p) (Fin b)).trans finProdFinEquiv

theorem colIndex (x : Blocks b p) : (col x).val = x.1.val + p*x.2.val := rfl

theorem colLower {x y : Blocks b p} (h : x.2 < y.2) : col x < col y := by
  change x.1.val + p*x.2.val < y.1.val + p*y.2.val
  have le := Nat.mul_le_mul_left p (show x.2.val + 1 ≤ y.2.val from h)
  rw [Nat.mul_add,Nat.mul_one] at le
  omega

def parent (perm : Children b p) (ord : Order b p) : Equiv.Perm (Fin (b*p)) :=
  ord.symm.trans ((Equiv.prodCongrLeft perm).trans col)

theorem parentAt (perm : Children b p) (ord : Order b p) (i : Fin p) (j : Fin b) :
    parent perm ord (ord (i,j)) = col (perm j i,j) := by
  simp [parent]

def rowBody (perm : Children b p) (ord : Order b p) (z : ℂ) :
    Matrix (Blocks b p) (Blocks b p) ℂ :=
  (phase (parent perm ord) z).submatrix ord col

def weighted (B : Matrix (Blocks b p) (Blocks b p) ℂ) (l : Blocks b p → ℝ)
    (prev : Blocks b p → Option (Blocks b p)) : Matrix (Blocks b p) (Blocks b p) ℂ :=
  Matrix.of fun i j => (Real.sqrt (l i) : ℂ) *
    (B i j - ((prev i).map (fun a => B a j)).getD 0)

end
end BitScale.Minor
