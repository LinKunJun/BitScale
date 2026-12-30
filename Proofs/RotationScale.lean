import RotationLog
namespace BitScale.Rotation
open Complex

theorem energyScale (l : List ℂ) (c : ℂ) :
    energy (l.map (c*·)) = normSq c * energy l := by
  induction l with
  | nil => simp [energy]
  | cons a l ih => simp only [List.map_cons,energy,normSq_mul,ih,mul_add]

theorem gapScale (l : List ℂ) (a c : ℂ) :
    gap (c*a) (l.map (c*·)) = normSq c * gap a l := by
  induction l generalizing a with
  | nil => simp [gap]
  | cons b l ih =>
    rw [List.map_cons,gap,←mul_sub,normSq_mul,ih,gap,mul_add]

theorem runScale (l : List ℂ) (α c z : ℂ) (v : Bits) :
    run α (l.map (c*·)) v (c*z) = c * run α l v z := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,run,ih]
    split <;> ring

theorem workScale (l h : List ℂ) (α c : ℂ) (v : Bits) :
    work α v (h.map (c*·)) (l.map (c*·)) = normSq c * work α v h l := by
  induction l generalizing h with
  | nil => simp [work]
  | cons b l ih =>
    rw [List.map_cons,work,List.length_map,runScale,normSq_mul,normSq_mul,work,mul_add]
    have e : h.map (c*·) ++ [c*b] = (h++[b]).map (c*·) := by simp
    rw [e,ih];split <;> rfl

theorem gainsScale (l t : List ℂ) (α c : ℂ) (v : Bits) :
    gains (l.map (c*·)) α v (t.map (c*·)) = normSq c * gains l α v t := by
  induction t with
  | nil => simp [gains]
  | cons b l ih =>
    rw [List.map_cons,gains,runScale,normSq_mul,ih,gains,mul_add]

theorem Sscale (l t : List ℂ) (α c : ℂ) (v : Bits) :
    S α (l.map (c*·)) (t.map (c*·)) v = normSq c * S α l t v := by
  unfold S
  rw [gainsScale,mul_add]
  exact congrArg (· + _) (workScale l [] α c v)

theorem gapAppend (l t : List ℂ) (a : ℂ) :
    gap a (l++t) = gap a l + gap (l.getLast?.getD a) t := by
  induction l generalizing a with
  | nil => simp [gap]
  | cons b l ih =>
    rw [List.cons_append,gap,gap,ih]
    cases l with
    | nil => simp [add_assoc]
    | cons x xs =>
      have e : (x::xs).getLast? = some ((x::xs).getLast (by simp)) := List.getLast?_eq_getLast _
      simp [add_assoc,e]

theorem gapPos (l : List ℂ) (a : ℂ) : 0 ≤ gap a l := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih => exact add_nonneg (normSq_nonneg _) (ih b)

theorem randomRotation (α : ℂ) (unit : normSq α = 1) (small : normSq ((1+α)/2) ≤ 1/4)
    (l t : List ℂ) (nonzero : 0 < energy (l++t))
    (b : ℝ) (bp : 0 < b) (big : 10000000 ≤ Real.log b)
    (size : ((l++t).length:ℝ) ≤ b) (bl : b ≤ 32000000*t.length) :
    Real.log (Real.exp (Real.log b /4000)*gap 0 l + gap (l.getLast?.getD 0) t/b^3) ≤
    avg l.length (fun v => Real.log (S α l t v)) := by
  let x := Real.exp (Real.log b/4000)*gap 0 l
  let y := gap (l.getLast?.getD 0) t/b^3
  let m := avg l.length (fun v => Real.log (S α l t v))
  have one := Real.log_le_sub_one_of_pos bp
  have lb : 1 ≤ b := by linarith
  have inv (v) := inverse α unit l t v b lb size
  have pos (v) : 0 < S α l t v := by
    by_contra! h
    linarith only [nonzero,inv v,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 10*b^2 by positivity) h]
  have last (v) : 2*y ≤ S α l t v := by
    have h := gapUpper 0 (l++t)
    rw [gapAppend] at h
    simp only [map_zero, mul_zero, zero_add] at h
    unfold y
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (pow_pos bp 3)).mpr
    have e : 80*b^2*S α l t v ≤ b^3*S α l t v := by
      apply mul_le_mul_of_nonneg_right _ (pos _).le
      linarith only [mul_le_mul_of_nonneg_right (show 80 ≤ b by linarith) (sq_nonneg b)]
    linarith only [h,inv v,e,gapPos l 0]
  have lo : 2*y ≤ Real.exp m := by
    by_cases h : 0 < y
    · apply (Real.log_le_iff_le_exp (by positivity : 0 < 2*y)).mp
      have e := avgLe l.length (f:=fun _ => Real.log (2*y)) (g:=fun v => Real.log (S α l t v))
        (fun v => Real.log_le_log (by positivity) (last v))
      rw [avgConst] at e
      exact e
    · linarith [Real.exp_pos m]
  have hi : 2*x ≤ Real.exp m := by
    by_cases g : 0 < gap 0 l
    · have ep : 0 < energy l := by
        have h := gapUpper 0 l
        simp at h
        linarith
      let c := ((Real.sqrt (energy l):ℂ))⁻¹
      have cn : normSq c = (energy l)⁻¹ := by
        unfold c
        rw [normSq_inv,normSq_ofReal,Real.mul_self_sqrt ep.le]
      have cp : 0 < normSq c := by rw [cn];positivity
      have eq : gap 0 (l.map (c*·)) = normSq c*gap 0 l := by simpa using gapScale l 0 c
      have norm : energy (l.map (c*·)) = 1 := by
        rw [energyScale,cn,inv_mul_cancel₀ ep.ne']
      have a := normalized α unit small (l.map (c*·)) (t.map (c*·))
        (by rw [eq]; exact mul_pos cp g) norm b bp big
        (by simpa only [List.length_append,List.length_map] using size) (by simpa using bl)
      rw [eq,List.length_map,Real.log_mul cp.ne' g.ne'] at a
      have d (v) : Real.log (S α (List.map (c*·) l) (List.map (c*·) t) v) =
          Real.log (normSq c) + Real.log (S α l t v) := by
        rw [Sscale,Real.log_mul cp.ne' (pos _).ne']
      simp only [d] at a
      rw [avgPlus,avgConst] at a
      apply (Real.log_le_iff_le_exp (by unfold x; positivity : 0 < 2*x)).mp
      unfold x m
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (Real.exp_pos _).ne' g.ne',Real.log_exp]
      linarith
    · have e := le_antisymm (le_of_not_gt g) (gapPos l 0)
      unfold x
      rw [e,mul_zero,mul_zero]
      exact (Real.exp_pos m).le
  change Real.log (x+y) ≤ m
  have sum : 0 < x+y := by
    have g : 0 < gap 0 (l++t) := by
      have zero (k : List ℂ) (h : gap 0 k ≤ 0) : energy k = 0 := by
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
      exact lt_of_not_ge (fun h => nonzero.ne' (zero _ h))
    rw [gapAppend] at g
    have px := Real.exp_pos (Real.log b /4000)
    unfold x y
    rcases lt_or_eq_of_le (gapPos l 0) with p|p
    · exact add_pos_of_pos_of_nonneg (mul_pos px p) (div_nonneg (gapPos _ _) (pow_pos bp _).le)
    · rw [←p,mul_zero,zero_add]
      exact div_pos (by linarith) (pow_pos bp _)
  exact (Real.log_le_iff_le_exp sum).mpr (by linarith only [hi,lo])
#print axioms randomRotation
end BitScale.Rotation
