import AnalysisBounds

namespace BitScale.Minor
open Matrix Finset Real
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
def vol (A : Matrix I J ℂ) := ‖(1 + Aᴴ * A).det‖
def logvol (A : Matrix I J ℂ) := log (vol A)
def enum (s : Finset I) {k : ℕ} (h : s.card = k) : Fin k → I :=
  fun i => ((Fintype.equivFinOfCardEq (show Fintype.card ↥s = k by simp [h])).symm i).val

theorem enum_injective (s : Finset I) {k : ℕ} (h : s.card = k) :
    Function.Injective (enum s h) :=
  fun _ _ eq => (Fintype.equivFinOfCardEq (show Fintype.card ↥s = k by simp [h])).symm.injective
    (Subtype.ext eq)
def minor (A : Matrix I J ℂ) (s : Finset I) (t : Finset J) : ℂ :=
  if h : s.card = t.card then (A.submatrix (enum s h) (enum t rfl)).det else 0

def Z (k : ℕ) (A : Matrix I J ℂ) :=
  ∑ s : Finset I, ∑ t : Finset J, if t.card = k then ‖minor A s t‖^2 else 0

-- Textbook linear algebra inputs. Statements are uniform in rectangular
-- matrices, with no hypothesis about shortest paths or the permutation.
-- Cauchy–Binet for [I; A], summed over column ranks; cf. Horn & Johnson,
-- Matrix Analysis, 2nd ed., §0.8 (determinants).
axiom gramExpansion (A : Matrix I J ℂ) :
    vol A = ∑ s : Finset I, ∑ t : Finset J, ‖minor A s t‖^2
-- Cauchy–Binet on submatrices of a product (zero extension for unequal sizes).
axiom minorMul (A : Matrix I J ℂ) (B : Matrix J K ℂ) (s : Finset I) (t : Finset K) :
    minor (A*B) s t = ∑ u : Finset J, minor A s u * minor B u t
-- Hadamard inequality, column form, applied to [I; A].
-- Horn & Johnson, Matrix Analysis, 2nd ed., §7.8 (determinant inequalities).
axiom gramHadamard (A : Matrix I J ℂ) :
    vol A ≤ ∏ j, (1 + ∑ i, ‖A i j‖^2)
-- Fischer determinant inequality on the two diagonal blocks of
-- I + (X,Y)* (X,Y); equivalently the subadditivity of log det(I+·)
-- on positive semidefinite matrices. Same reference §7.8.
axiom gramSplit (A B : Matrix I J ℂ) (h : ∀ j, (∀ i, A i j = 0) ∨ (∀ i, B i j = 0)) :
    vol (A+B) ≤ vol A * vol B

theorem atLeastOne (A : Matrix I J ℂ) : 1 ≤ vol A := by
  rw [gramExpansion]
  have a : ∀ s : Finset I, 0 ≤ ∑ t : Finset J, ‖minor A s t‖^2 :=
    fun _ => sum_nonneg fun _ _ => sq_nonneg _
  apply le_trans _ (single_le_sum (fun i _ => a i) (mem_univ ∅))
  apply le_trans _ (single_le_sum (fun t _ => sq_nonneg ‖minor A ∅ t‖) (mem_univ ∅))
  simp [minor]

theorem phaseLe (A : Matrix I J ℂ) (k : ℕ) : log (Z k A) ≤ logvol A := by
  have nonneg : 0 ≤ Z k A :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
  rcases nonneg.eq_or_lt with e|lt
  · rw [←e,log_zero]
    exact log_nonneg (atLeastOne A)
  apply log_le_log lt
  rw [gramExpansion]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp [sq_nonneg]

theorem volMul (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    vol (A*B) ≤ vol A * vol B := by
  rw [gramExpansion,gramExpansion,gramExpansion]
  rw [sum_mul]
  apply sum_le_sum
  intro s _
  rw [sum_comm (f:=fun u t => ‖minor B u t‖^2),mul_sum]
  apply sum_le_sum
  intro t _
  rw [minorMul]
  have h : ‖∑ u : Finset J, minor A s u * minor B u t‖ ≤
      ∑ u : Finset J, ‖minor A s u‖ * ‖minor B u t‖ := by
    simpa only [norm_mul] using norm_sum_le (univ : Finset (Finset J))
      (fun u => minor A s u * minor B u t)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)

theorem logMul (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    logvol (A*B) ≤ logvol A + logvol B := by
  have hp (C : Matrix I J ℂ) := lt_of_lt_of_le zero_lt_one (atLeastOne C)
  unfold logvol
  rw [←log_mul (hp A).ne' (lt_of_lt_of_le zero_lt_one (atLeastOne B)).ne']
  exact log_le_log (zero_lt_one.trans_le (atLeastOne _)) (volMul A B)

theorem logSplit (A B : Matrix I J ℂ) (h : ∀ j, (∀ i, A i j = 0) ∨ (∀ i, B i j = 0)) :
    logvol (A+B) ≤ logvol A + logvol B := by
  unfold logvol
  rw [←log_mul (lt_of_lt_of_le zero_lt_one (atLeastOne A)).ne'
    (lt_of_lt_of_le zero_lt_one (atLeastOne B)).ne']
  exact log_le_log (zero_lt_one.trans_le (atLeastOne _)) (gramSplit A B h)

theorem logColumn (A : Matrix I J ℂ) (C : J → ℝ) (b : ∀ j, (∑ i, ‖A i j‖^2) ≤ C j) :
    logvol A ≤ ∑ j, log (1 + C j) := by
  have hh (j : J) : 0 < 1 + C j := by
    have nn : 0 ≤ C j := le_trans (sum_nonneg fun i _ => sq_nonneg _) (b j)
    linarith
  have ha (j : J) : 0 < 1 + ∑ i, ‖A i j‖^2 := by exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_trans _ (sum_le_sum (fun j _ => log_le_log (ha j) (add_le_add le_rfl (b j))))
  rw [←log_prod (fun j _ => (ha j).ne')]
  apply log_le_log (zero_lt_one.trans_le (atLeastOne A))
  exact gramHadamard A
theorem logUniform (A : Matrix I J ℂ) (C : ℝ) (b : ∀ j, (∑ i, ‖A i j‖^2) ≤ C) :
    logvol A ≤ (Fintype.card J:ℝ)*log (1+C) := by
  simpa using logColumn A (fun _ => C) b
end
end BitScale.Minor
