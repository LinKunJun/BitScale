import BlockTriReindex
import RotationPhase
import OccMass

namespace BitScale.Minor
open Matrix Finset Real
noncomputable section
variable {b p : ℕ}

def Preserved (ord : Order b p) :=
  ∀ j : Fin b, ∀ s t : Fin p, ord (s,j) < ord (t,j) ↔ s < t

def previousCount (ord : Order b p) (r : Blocks b p) :=
  (univ.filter (fun s => ord s < ord r ∧ s.2 < r.2)).card

def levelRank (perm : Children b p) (x : Blocks b p) :=
  col (perm x.2 x.1,x.2)

theorem parentEval (perm : Children b p) (ord : Order b p) (r : Blocks b p) :
    parent perm ord (ord r) = levelRank perm r := by
  obtain ⟨t,j⟩ := r
  exact parentAt perm ord t j

theorem parentCount (perm : Children b p) (ord : Order b p) (r d : Blocks b p) :
    F (parent perm ord) (ord r).val (col d).val =
      ∑ s : Blocks b p, if ord s < ord r ∧ levelRank perm s < col d then 1 else 0 := by
  unfold F
  rw [← Nat.cast_id (Finset.card _),←sum_boole]
  rw [←Equiv.sum_comp ord]
  apply sum_congr rfl
  intro s _
  rw [parentEval]
  simp

theorem countStable (perm : Children b p) (u v : Order b p) (r : Blocks b p)
    (eq : ∀ a, u a < u r ↔ v a < v r) (z : ℂ) :
    rowBody perm u z r = rowBody perm v z r := by
  funext d
  unfold rowBody phase
  simp only [submatrix_apply,of_apply,Rotation.succCount,parentEval,parentCount,eq]

theorem bodyLower (perm : Children b p) (ord : Order b p) (z : ℂ)
    (r d : Blocks b p) (h : r.2 < d.2) :
    rowBody perm ord z r d = 0 := by
  have less : (parent perm ord (ord r)).val < (col d).val := by
    rw [parentEval]; exact colLower (x:=(perm r.2 r.1,r.2)) h
  unfold rowBody phase
  simp only [submatrix_apply,of_apply,Rotation.succCount,ite_eq_left less,pow_succ]
  ring

theorem rankWithin (perm : Children b p) (s : Blocks b p) (d : Fin p) (j : Fin b) :
    levelRank perm s < col (d,j) ↔ s.2 < j ∨ (s.2 = j ∧ perm j s.1 < d) := by
  obtain ⟨x,y⟩ := s
  rcases lt_trichotomy y j with h|h|h
  · exact iff_of_true (colLower (x:=(perm y x,y)) h) (.inl h)
  · subst y
    simp [levelRank,colIndex,-Fin.val_fin_lt,Fin.lt_def]
  · exact iff_of_false (not_lt.mpr (colLower (x:=(d,j)) (y:=(perm y x,y)) h).le)
      (by simp [h.ne',not_lt.mpr h.le])

theorem countWithin (perm : Children b p) (ord : Order b p) (pres : Preserved ord)
    (t : Fin p) (j : Fin b) (d : Fin p) :
    F (parent perm ord) (ord (t,j)).val (col (d,j)).val =
      previousCount ord (t,j) + F (perm j) t.val d.val := by
  rw [parentCount]
  let f := fun s : Blocks b p => if ord s < ord (t,j) ∧ s.2 < j then (1:ℕ) else 0
  let g := fun x : Fin p => if x < t ∧ perm j x < d then (1:ℕ) else 0
  have eq (s : Blocks b p) :
      (if ord s < ord (t,j) ∧ levelRank perm s < col (d,j) then (1:ℕ) else 0) =
      f s + if s.2 = j then g s.1 else 0 := by
    simp only [rankWithin]
    obtain ⟨x,y⟩ := s
    by_cases e : y = j
    · subst y
      simp [f,g,pres j]
    · simp [f,e]
  simp only [eq,sum_add_distrib]
  congr 1
  · simp [f,previousCount]
  · rw [Fintype.sum_prod_type]
    simp [g,F]

theorem bodyDiag (perm : Children b p) (ord : Order b p) (pres : Preserved ord) (z : ℂ)
    (t : Fin p) (j : Fin b) (d : Fin p) :
    rowBody perm ord z (t,j) (d,j) =
      z^(previousCount ord (t,j)) * phase (perm j) z t d := by
  have less : (parent perm ord (ord (t,j))).val < (col (d,j)).val ↔
      (perm j t).val < d.val := by
    rw [parentAt]
    simp [colIndex]
  unfold rowBody phase
  simp only [submatrix_apply,of_apply,Rotation.succCount,countWithin perm ord pres,less]
  simp only [pow_add]
  ring
#print axioms bodyDiag
#print axioms countStable
end
end BitScale.Minor
namespace BitScale.Minor
open Matrix Finset Real
noncomputable section
variable {b p : ℕ}

theorem weightedSelected {I : Type} [DecidableEq I] (perm : Children b p)
    (ord : Order b p) (pres : Preserved ord) (z : ℂ) (unit : ‖z‖ = 1)
    (l : Blocks b p → ℝ) (lp : ∀ i, 0 < l i)
    (prev : Blocks b p → Option (Blocks b p)) (earlier : ∀ i j, prev i = some j → j.2 < i.2)
    (occ : Finset (Blocks b p) → I) (k : ℕ) :
    Occ.Selected (fun j => phase (perm j) z) k l (weighted (rowBody perm ord z) l prev) occ := by
  intro x
  let scalar := fun i => (Real.sqrt (l i):ℂ) * z^(previousCount ord i)
  have vanish (u v : Blocks b p) (h : u.2 ≤ v.2) :
      ((prev u).map (fun a => rowBody perm ord z a v)).getD 0 = 0 := by
    cases e : prev u with
    | none => rfl
    | some j => exact bodyLower perm ord z j v (lt_of_lt_of_le (earlier u j e) h)
  apply occupied_lower _ _ _ scalar _ _ _ lp
  · intro u v hv
    rw [weighted,of_apply,vanish _ _ hv.le,bodyLower _ _ _ _ _ hv,sub_zero,mul_zero]
  · intro i j y
    rw [weighted,of_apply,vanish (i,j) (y,j) le_rfl,sub_zero,bodyDiag perm ord pres]
    simp only [scalar,mul_assoc]
  · intro i
    simp only [scalar,norm_mul,norm_pow,unit,one_pow,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),Real.sq_sqrt (lp i).le]

#print axioms weightedSelected
end
end BitScale.Minor
