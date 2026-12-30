import AnalysisBounds
namespace BitScale.Sampling
open Finset Real
variable {R T : Type} [Fintype R] [Fintype T]

theorem secondMoment (U : R → T → ℝ) (τ : ℝ) (ht : 0 ≤ τ)
    (bounded : ∀ x z, (U x z)^2 ≤ 1)
    (cross : ∀ x y, x ≠ y → ∑ z, U x z * U y z ≤ τ * Fintype.card T) :
    ∑ z, (∑ x, U x z)^2 ≤ (Fintype.card R:ℝ)*Fintype.card T +
        (Fintype.card R:ℝ)^2*τ*Fintype.card T := by
  classical
  have pairBound (x y : R) :
      ∑ z, U x z * U y z ≤ (if x=y then (Fintype.card T:ℝ) else 0) + τ * Fintype.card T := by
    by_cases e : x=y
    · subst y
      simp only [↓reduceIte]
      apply le_trans (b := ∑ _z : T, (1:ℝ))
      · exact sum_le_sum (fun z _ => by simpa [sq] using bounded x z)
      · simp; positivity
    · simpa [e] using cross x y e
  have flat (f : R → R → T → ℝ) : (∑ z, ∑ x, ∑ y, f x y z) =
      ∑ x, ∑ y, ∑ z, f x y z := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [sq,sum_mul,mul_sum]
  rw [flat (fun x y z => U y z * U x z)]
  apply le_trans (sum_le_sum (fun x _ => sum_le_sum (fun y _ => by simpa [mul_comm,eq_comm] using pairBound y x)))
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem survival (U : R → T → ℝ) (good : Finset T) (η δ τ : ℝ)
    (ht : τ = η^2*δ/8) (hp : 0 < η) (hd : 0 < δ)
    (long : 4 < (Fintype.card R:ℝ)*η^2*δ) (many : 0 < Fintype.card T)
    (bounded : ∀ x z, (U x z)^2 ≤ 1)
    (cross : ∀ x y, x ≠ y → ∑ z, U x z * U y z ≤ τ * Fintype.card T)
    (negative : ∀ z ∈ good, ∀ x, U x z ≤ -η) :
    (good.card:ℝ) < δ * Fintype.card T := by
  have moment := secondMoment U τ (by rw [ht]; positivity) bounded cross
  have lower (z) (h : z ∈ good) :
      ((Fintype.card R:ℝ)*η)^2 ≤ (∑ x, U x z)^2 := by
    have b := sum_le_sum (s:=univ) (fun x _ => negative z h x)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_neg] at b
    rw [←neg_sq (∑ x, U x z)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have top := (sum_le_sum lower).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun z _ _ => sq_nonneg _))
  rw [sum_const,nsmul_eq_mul] at top
  have rp : 0 < (Fintype.card R:ℝ) := by
    by_contra! h
    have e := le_antisymm h (by positivity)
    rw [e,zero_mul,zero_mul] at long
    norm_num at long
  have tp : 0 < (Fintype.card T:ℝ) := by exact_mod_cast many
  apply lt_of_mul_lt_mul_right _ (sq_nonneg ((Fintype.card R:ℝ)*η))
  rw [ht] at moment
  linarith only [top,moment,
    mul_lt_mul_of_pos_right long (mul_pos rp tp),mul_pos rp tp]

/-- Reduction of the matrix Bernstein exponent at the paper's cutoff. -/
theorem exponent (τ S W J : ℝ) (t : 0 < τ) (s : 0 < S) (w : 0 < W)
    (j : 0 < J) (small : τ ≤ W) :
    τ^2*S/(12*W^2) ≤
      (τ*S*J/2)^2/(2*(S*(W*J)^2+(2*W*J)*(τ*S*J/2)/3)) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right small
      (show 0 ≤ τ^2*S^2*J^2*W by positivity),
    show 0 ≤ τ^2*S^2*J^2*W^2 by positivity]

theorem probability (R S W J M τ : ℝ) (r : 0 < R) (s : 0 < S)
    (w : 0 < W) (j : 0 < J) (m : 0 < M) (t : 0 < τ) (small : τ ≤ W)
    (hS : 16*(W/τ)^2 * log (8*R^3*S*M) ≤ S) :
    R^2*((2*(2*R*S*M))*exp (-((τ*S*J/2)^2/(2*(S*(W*J)^2+(2*W*J)*(τ*S*J/2)/3))))) < 1 := by
  have exp' := exponent τ S W J t s w j small
  have lhs : log (8*R^3*S*M) ≤ τ^2*S/(16*W^2) := by
    rw [div_pow] at hS
    field_simp at hS ⊢
    linarith only [hS]
  have gap : τ^2*S/(16*W^2) ≤ τ^2*S/(12*W^2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have h := exp_le_exp.mpr (neg_le_neg (lhs.trans (gap.trans exp')))
  rw [exp_neg (log _), exp_log (by positivity)] at h
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(2*R*S*M))) (sq_nonneg R))
  field_simp
  nlinarith

#print axioms survival
#print axioms probability
end BitScale.Sampling
