import RotationRows
namespace BitScale.Rotation
open Complex Real

theorem largeLog (b L : ℝ) (bp : 0 < b) (big : 10000000 ≤ Real.log b)
    (bl : b ≤ 32000000*L) :
    1 ≤ b ∧ 6 ≤ L ∧
    Real.log 4 - Real.log τ + (Real.log 10 + 2*Real.log b)/1000000 + Real.log 2 +
      Real.log b / 4000 ≤ Real.log (L/6) / 1728 := by
  have lp : 0 < L := by linarith
  have e : Real.log b ≤ Real.log ((10:ℝ)^9 * (L/6)) :=
    Real.log_le_log bp (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at e
  have t : τ = 1/((10:ℝ)^22) := by unfold τ;norm_num
  have t1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)
  have t2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have t3 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  have l6 := Real.log_le_sub_one_of_pos (show 0 < L/6 by positivity)
  rw [t,Real.log_div (by norm_num) (by norm_num),Real.log_one,Real.log_pow]
  norm_num at e ⊢
  constructor
  · linarith [Real.log_le_sub_one_of_pos bp]
  constructor <;> linarith

theorem pointLog (s g b L : ℝ) (bp : 0 < b) (lb : 1 ≤ b)
    (gpos : 0 < g) (gu : g ≤ 4) (sp : 0 < s)
    (inv : 1 ≤ 10 * b^2 * s) (len : 6 ≤ L) :
    Real.log g + Real.log τ - Real.log 4 +
    Real.log (L/6) * (if L*g/6 ≤ s then 1 else 0) +
    (-(Real.log 10 + 2*Real.log b)) * (if s < τ then 1 else 0) ≤ Real.log s := by
  have t0 : 0 < τ := by unfold τ;norm_num
  have t1 : τ ≤ 4 := by unfold τ;norm_num
  have fine := Real.log_le_log t0 t1
  have good := Real.log_le_log gpos gu
  have lp := Real.log_nonneg lb
  have l10 := Real.log_nonneg (show (1:ℝ) ≤ 10 by norm_num)
  split
  · rename_i h
    have z : (L/6)*g ≤ s := by linarith
    have l := Real.log_le_log (show 0 < (L/6)*g by apply mul_pos _ gpos;linarith) z
    rw [Real.log_mul (by linarith) gpos.ne'] at l
    split <;> linarith
  · split
    · have h := Real.log_nonneg inv
      rw [Real.log_mul (by positivity) sp.ne',Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
      have low : Real.log τ ≤ 0 := (Real.log_le_sub_one_of_pos t0).trans (by unfold τ;norm_num)
      norm_num at h;linarith
    · rename_i h
      linarith [Real.log_le_log t0 (le_of_not_gt h)]

theorem normalized (α : ℂ) (unit : normSq α = 1) (small : normSq ((1+α)/2) ≤ 1/4)
    (l t : List ℂ) (g : 0 < gap 0 l) (norm : energy l = 1)
    (b : ℝ) (bp : 0 < b) (big : 10000000 ≤ Real.log b)
    (size : ((l++t).length:ℝ) ≤ b) (bl : b ≤ 32000000*t.length) :
    Real.log (gap 0 l) + Real.log 2 + Real.log b / 4000 ≤
      avg l.length (fun v => Real.log (S α l t v)) := by
  obtain ⟨lb,len,main⟩ := largeLog _ _ bp big bl
  have lo := lowerTail α unit small l norm (S α l t) (SgeChosen _ _ _) (SgeEntry _ _ _)
  have ne : t ≠ [] := by intro e;rw [e] at len; norm_num at len
  have hi := positiveTail α unit small l t g ne (S α l t) (SgeGain _ _ _)
  have gu : gap 0 l ≤ 4 := by simpa [norm] using gapUpper 0 l
  have inv (v) : 1 ≤ 10*b^2*S α l t v := by
    have e := inverse α unit l t v b lb size
    rw [splitEnergy,norm] at e
    linarith [(nonneg t 0).1]
  have pos (v) : 0 < S α l t v := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 10*b^2 by positivity) h, inv v]
  have mean := avgLe l.length fun v => pointLog _ _ _ _ bp lb g gu (pos v) (inv v) len
  rw [avgPlus,avgPlus,avgConst,avgMul,avgMul] at mean
  have a := Real.log_nonneg (by linarith : 1 ≤ (t.length:ℝ)/6)
  have y : 0 ≤ Real.log 10 + 2*Real.log b := by
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 10)]
  linarith only [mean, main, mul_le_mul_of_nonneg_left hi a, mul_le_mul_of_nonneg_left lo y]

#print axioms normalized
end BitScale.Rotation
