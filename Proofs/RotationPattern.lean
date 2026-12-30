import RotationScalar

namespace BitScale.Rotation
open Complex BitScale.Minor Finset Matrix
noncomputable section
variable {X : Type} [DecidableEq X]

theorem largePattern (α : ℂ) (unit : normSq α = 1) (small : normSq ((1+α)/2) ≤ 1/4)
    (l t : List X) (B W : X → ℂ) (Y : Bits → X → ℂ) (wt : X → ℝ)
    (nd : (l++t).Nodup)
    (dif : Differs (l++t) B W wt)
    (rot : Rotates α l.length (l++t) B Y)
    (b : ℝ) (big : 10000000 ≤ Real.log b) (size : ((l++t).length:ℝ) ≤ b)
    (budget : b ≤ 32000000*t.length)
    (p : ∀ i ∈ l, wt i = Real.exp (Real.log b/4000))
    (q : ∀ i ∈ t, wt i = (b^3)⁻¹) :
    Occ.Pattern l.length 1 b (∑ i ∈ (l++t).toFinset, ‖W i‖^2)
       (fun v => ∑ i ∈ (l++t).toFinset, ‖Y v i‖^2) ∧
    ∀ v, (∑ i ∈ (l++t).toFinset, ‖W i‖^2) ≤ b^4*∑ i ∈ (l++t).toFinset, ‖Y v i‖^2 := by
  have a : ∑ i ∈ (l++t).toFinset, ‖W i‖^2 = Occ.rotatedTarget (l.map B) (t.map B) b := by
    rw [List.sum_toFinset _ nd];exact weightEnergy _ _ _ _ _ dif b p q
  have c : ∀ v, ∑ i ∈ (l++t).toFinset, ‖Y v i‖^2 = S α (l.map B) (t.map B) v := by
    intro v
    rw [List.sum_toFinset _ nd];exact rowEnergy _ _ _ _ _ rot v
  have sz : (((l.map B)++(t.map B)).length:ℝ) ≤ b := by simp [List.length_append] at *;exact size
  constructor
  · exact .inr (.inr (.inl ⟨rfl,α,l.map B,t.map B,unit,small,by simp,sz,by simpa using budget,a,funext c⟩))
  intro v
  rw [a,c]
  have bp : 0 < b := by
    have le := (Nat.cast_nonneg (α:=ℝ) (l++t).length).trans size
    by_contra! g
    rw [le_antisymm g le,Real.log_zero] at big
    norm_num at big
  have lb : 80 ≤ b := by linarith [Real.log_le_sub_one_of_pos bp]
  have inv := inverse α unit (l.map B) (t.map B) v b (by linarith) sz
  have g := gapUpper 0 ((l.map B)++(t.map B))
  rw [gapAppend] at g
  simp only [map_zero,mul_zero,zero_add] at g
  have expLe : Real.exp (Real.log b/4000) ≤ b := by
    exact (Real.exp_le_exp.mpr (by linarith : Real.log b/4000 ≤ Real.log b)).trans_eq (Real.exp_log bp)
  have h : (b^3)⁻¹ ≤ b := by
    calc
      (b^3)⁻¹ ≤ (1:ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : 1 ≤ b))
      _ ≤ _ := by linarith
  have non := (selectedPos _ _).trans (SgeChosen α (l.map B) (t.map B) v)
  have budget' : 40*b^3 ≤ b^4 := by
    linarith only [mul_le_mul_of_nonneg_right (show 40 ≤ b by linarith) (pow_pos bp 3).le]
  unfold Occ.rotatedTarget
  rw [div_eq_mul_inv _ (b^3)]
  linarith only [mul_le_mul_of_nonneg_right budget' non,mul_le_mul_of_nonneg_left inv bp.le,
    mul_le_mul_of_nonneg_left g bp.le, mul_le_mul_of_nonneg_right expLe (gapPos (l.map B) 0),
    mul_le_mul_of_nonneg_left h (gapPos (t.map B) ((l.map B).getLast?.getD 0))]

theorem smallPattern (t : List X) (B W : X → ℂ) (Y : Bits → X → ℂ) (wt : X → ℝ)
    (nd : t.Nodup) (dif : Differs t B W wt)
    (rot : ∀ v, ∀ i ∈ t, Y v i = B i)
    (b : ℝ) (lb : 1 ≤ b) (q : ∀ i ∈ t, wt i = 1/4) :
    Occ.Pattern 0 1 b (∑ i ∈ t.toFinset, ‖W i‖^2)
       (fun v => ∑ i ∈ t.toFinset, ‖Y v i‖^2) ∧
    ∀ v, (∑ i ∈ t.toFinset, ‖W i‖^2) ≤ b^4*∑ i ∈ t.toFinset, ‖Y v i‖^2 := by
  have g : ∀ v, (∑ i ∈ t.toFinset, ‖W i‖^2) ≤ ∑ i ∈ t.toFinset, ‖Y v i‖^2 := by
    intro v
    rw [Finset.sum_congr rfl (g:=fun i => ‖B i‖^2) (s₁:=t.toFinset)
      (f:=fun i => ‖Y v i‖^2) (fun i hi => by rw [rot v i (List.mem_toFinset.mp hi)])]
    rw [List.sum_toFinset _ nd,List.sum_toFinset _ nd]
    have h := diffEnergy _ t [] [] _ _ _ (by simp) dif (1/4) q
    rw [h]
    have e := gapUpper 0 (t.map B)
    rw [←energySum] at e
    simp only [List.map_nil,List.getLast?_nil,Option.getD_none,List.map_map,Function.comp_def,
      map_zero,mul_zero,zero_add,Complex.sq_norm] at e ⊢
    linarith only [e]
  refine ⟨.inr (.inl ⟨rfl,g⟩),fun v => (g v).trans ?_⟩
  exact le_mul_of_one_le_left (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (one_le_pow₀ lb)

variable {b p : ℕ}
theorem matrixDiff (B : Matrix (Blocks b p) (Blocks b p) ℂ) (wt : Blocks b p → ℝ)
    (prev : Blocks b p → Option (Blocks b p)) (f : (Blocks b p → ℂ) →ₗ[ℂ] ℂ)
    (L : List (Blocks b p)) (pred : ∀ a j k, L = j++a::k → prev a = j.getLast?)
    (nn : ∀ i ∈ L, 0 ≤ wt i) :
    Differs L (fun i => f (B i)) (fun i => f (weighted B wt prev i)) wt := by
  intro a j k e
  have n := nn a (by rw [e];simp)
  have val : weighted B wt prev a =
      (Real.sqrt (wt a) : ℂ) • (B a - (j.getLast?.map B).getD 0) := by
    funext i
    simp only [weighted,Matrix.of_apply,pred a j k e,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    cases j.getLast? <;> rfl
  dsimp only
  rw [val,map_smul,map_sub,List.getLast?_map,smul_eq_mul,Complex.sq_norm,normSq_mul,normSq_ofReal,Real.mul_self_sqrt n]
  cases j.getLast? with
  | none => change wt a * normSq (f (B a) - f 0) = wt a * normSq (f (B a) - 0); rw [map_zero]
  | some i => rfl

#print axioms largePattern
#print axioms smallPattern
#print axioms matrixDiff
end
end BitScale.Rotation
