import RotationFair
namespace BitScale.Occ
open Finset Real Rotation
noncomputable section
variable {I : Type}

theorem scalar (a x A X : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hp : 0 < a → 0 < x)
    (hA : 0 < A) (hX : 0 < X) :
    a*log x - a*log a ≤ a*(log X-log A) + (A/X)*x - a := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simpa using mul_nonneg (div_pos hA hX).le hx
  · have he := hp h
    have k := log_le_sub_one_of_pos (show 0 < (x*A)/(a*X) by positivity)
    rw [log_div (by positivity) (by positivity),log_mul he.ne' hA.ne',log_mul h.ne' hX.ne'] at k
    have le := mul_le_mul_of_nonneg_left k h.le
    rw [mul_sub a,mul_sub a,show a*((x*A)/(a*X)) = A/X*x by field_simp,mul_one] at le
    linarith

theorem tangent (s : Finset I) (a x : I → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hp : ∀ i ∈ s, 0 < a i → 0 < x i) (hA : 0 < ∑ i ∈ s, a i) :
    ∑ i ∈ s, a i*log (x i) - ∑ i ∈ s, a i*log (a i) ≤
    (∑ i ∈ s, a i) * (log (∑ i ∈ s, x i) - log (∑ i ∈ s, a i)) := by
  have hX : 0 < ∑ i ∈ s, x i := by
    by_contra! low
    have g := sum_eq_zero_iff_of_nonneg hx |>.mp (le_antisymm low (sum_nonneg hx))
    have bad : ∑ i ∈ s, a i ≤ 0 :=
      sum_nonpos (fun i hi => le_of_not_gt (fun h => (hp i hi h).ne' (g i hi)))
    exact (not_le.mpr hA) bad
  have h := sum_le_sum (s:=s) fun i hi => scalar _ _ _ _ (ha i hi) (hx i hi) (hp i hi) hA hX
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,←sum_mul,←mul_sum,div_mul_cancel₀ _ hX.ne'] at h
  linarith

theorem avgSum (n : ℕ) (s : Finset I) (f : I → Bits → ℝ) :
    avg n (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, avg n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avgConst]
  | @insert i s h ih => simp only [sum_insert h,avgPlus,ih]

theorem avgSub (n : ℕ) (f g : Bits → ℝ) :
    avg n (fun v => f v - g v) = avg n f - avg n g := by
  simp_rw [sub_eq_add_neg,←neg_one_mul (g _)]
  rw [avgPlus,avgMul]
  ring

theorem logSum (n : ℕ) (s : Finset I) (a : I → ℝ) (x : I → Bits → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hx : ∀ i ∈ s, ∀ v, 0 ≤ x i v)
    (hp : ∀ i ∈ s, 0 < a i → ∀ v, 0 < x i v)
    (gain : ∀ i ∈ s, 0 < a i → log (a i) ≤ avg n (fun v => log (x i v)))
    (hA : 0 < ∑ i ∈ s, a i) :
    log (∑ i ∈ s, a i) ≤ avg n (fun v => log (∑ i ∈ s, x i v)) := by
  have diff := avgLe n (fun v => tangent s a (fun i => x i v) ha
    (fun i hi => hx i hi v) (fun i hi h => hp i hi h v) hA)
  rw [avgSub,avgSum,avgConst,avgMul,avgSub,avgConst] at diff
  simp_rw [avgMul] at diff
  have g : ∑ i ∈ s, a i*log (a i) ≤ ∑ i ∈ s, a i * avg n (fun v => log (x i v)) := by
    apply sum_le_sum
    intro i hi
    rcases (ha i hi).eq_or_lt with z|p
    · rw [←z,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (gain i hi p) p.le
  apply le_of_mul_le_mul_left _ hA
  linarith only [diff,g]

theorem weighted (s : Finset I) (m f : I → ℝ)
    (nn : ∀ i ∈ s, 0 ≤ m i) (unit : ∑ i ∈ s, m i = 1) :
    ∑ i ∈ s, m i * f i ≤ log (∑ i ∈ s, m i * exp (f i)) := by
  have h := tangent s m (fun i => m i*exp (f i)) nn
    (fun i hi => mul_nonneg (nn i hi) (exp_pos _).le)
    (fun i _ p => mul_pos p (exp_pos _)) (by rw [unit];norm_num)
  rw [unit,one_mul,log_one,sub_zero,←sum_sub_distrib] at h
  apply le_trans _ h
  apply sum_le_sum
  intro i hi
  rcases (nn _ hi).eq_or_lt with z|p
  · rw [←z];simp
  · rw [log_mul p.ne' (exp_pos _).ne',log_exp]
    exact le_of_eq (by ring)

#print axioms logSum
#print axioms weighted
end
end BitScale.Occ
