import RotationScale

namespace BitScale.Rotation
open Complex

theorem gapZero (k : List ℂ) (h : gap 0 k ≤ 0) : energy k = 0 := by
  induction k with
  | nil => rfl
  | cons a k ih =>
    rw [gap,sub_zero] at h
    have e : a = 0 := by
      by_contra ne
      linarith only [h, gapPos k a,normSq_pos.mpr ne]
    subst a
    simp at h
    rw [energy,ih h];simp

theorem shortRotation (l : List ℂ) (nz : 0 < energy l) :
    Real.log (gap 0 l / 4) ≤ Real.log (energy l) := by
  have g : 0 < gap 0 l := lt_of_not_ge (fun h => nz.ne' (gapZero _ h))
  have up := gapUpper 0 l
  simp at up
  exact Real.log_le_log (by positivity) (by linarith)

theorem floorBudget (b s : ℕ) (huge : 10000000 ≤ Real.log b)
    (lower : b ≤ 4*s) : (b:ℝ) ≤ 32000000 * ((s / 4000000 : ℕ) : ℝ) := by
  have pb : 0 < (b:ℝ) := by
    by_contra! e
    have f : (b:ℝ)=0 := le_antisymm e (Nat.cast_nonneg _)
    rw [f,Real.log_zero] at huge
    norm_num at huge
  have ll := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos pb)
  have logId := Real.log_pow (Real.sqrt b) 2
  rw [Real.sq_sqrt pb.le] at logId
  have hl : 10000 ≤ Real.sqrt b := by norm_num at logId; linarith
  have sq := pow_le_pow_left₀ (by norm_num) hl 2
  rw [Real.sq_sqrt pb.le] at sq
  have bs : (100000000:ℕ) ≤ b := by exact_mod_cast (show (100000000:ℝ) ≤ b by linarith)
  exact_mod_cast (show b ≤ 32000000 * (s / 4000000) by omega)

/-- Lemma F.2. l is the prefix of s - floor(s/4000000) positions,
t the final floor(s/4000000) positions. S evaluates the stated stable
reordering as a sequence of affine rotations. -/
theorem rotate (α : ℂ) (unit : normSq α = 1) (small : normSq ((1+α)/2) ≤ 1/4)
    (l t : List ℂ) (nonzero : 0 < energy (l++t))
    (b : ℕ) (big : 10000000 ≤ Real.log b)
    (size : (l++t).length ≤ b) (lower : b ≤ 4*(l++t).length)
    (floor : t.length = (l++t).length/4000000) :
    Real.log (Real.exp (Real.log b /4000)*gap 0 l + gap (l.getLast?.getD 0) t/(b:ℝ)^3) ≤
    avg l.length (fun v => Real.log (S α l t v)) := by
  have pb : 0 < (b:ℝ) := by
    by_contra! e
    have f : (b:ℝ)=0 := le_antisymm e (Nat.cast_nonneg _)
    rw [f,Real.log_zero] at big
    norm_num at big
  exact randomRotation α unit small l t nonzero b pb big (by exact_mod_cast size)
    (by rw [floor];exact floorBudget _ _ big lower)

theorem invLambda (α : ℂ) (unit : normSq α = 1) (l t : List ℂ) (b : ℝ)
    (lb : 80 ≤ b) (size : ((l++t).length:ℝ) ≤ b) (v : Bits) :
    2 * gap (l.getLast?.getD 0) t / b^3 ≤ S α l t v := by
  have h := gapUpper 0 (l++t)
  rw [gapAppend] at h
  simp only [map_zero, mul_zero, zero_add] at h
  have bp : 0 < b := by linarith
  have pos := (selectedPos l v).trans (SgeChosen α l t v)
  have inv := inverse α unit l t v b (by linarith) size
  apply (div_le_iff₀ (pow_pos bp 3)).mpr
  have e : 80*b^2*S α l t v ≤ b^3*S α l t v := by
    apply mul_le_mul_of_nonneg_right _ pos
    linarith only [mul_le_mul_of_nonneg_right lb (sq_nonneg b)]
  linarith only [h,inv,e,gapPos l 0]

#print axioms rotate
#print axioms shortRotation
#print axioms invLambda
end BitScale.Rotation
