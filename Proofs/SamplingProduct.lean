import SamplingTables
namespace BitScale.Sampling
open Finset Real

theorem slopeCeiling (B C : ℝ) (hb : 1 ≤ B) (hc : 1 ≤ C) :
    let S := ⌈4*B*log (4*B*C)⌉₊
    B*log (C*S) ≤ S ∧ (S:ℝ) ≤ 8*B*log (4*B*C) := by
  have bp : 0 < B := zero_lt_one.trans_le hb
  have cp : 0 < C := zero_lt_one.trans_le hc
  let x := log (4*B*C)
  have big : 4 ≤ 4*B*C := by nlinarith
  have g := log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 4*B*C))
  rw [log_inv] at g
  have h : (4*B*C)⁻¹ ≤ 1/4 := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) big
  have lb : 3/4 ≤ x := by unfold x;linarith
  have xp : 0 < x := by linarith
  let S := ⌈4*B*x⌉₊
  have lo : 4*B*x ≤ S := Nat.le_ceil _
  have hi : (S:ℝ) ≤ 8*B*x := by
    have b : 1 ≤ 4*B*x := by nlinarith
    have u := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*B*x)
    unfold S;linarith
  refine ⟨?_,hi⟩
  have s : 0 < (S:ℝ) := (by positivity : 0 < 4*B*x).trans_le lo
  have le := log_le_log (mul_pos cp s)
    (show C*S ≤ 4*B*C*(2*x) by linarith only [mul_le_mul_of_nonneg_left hi cp.le])
  rw [log_mul (show 4*B*C ≠ 0 by positivity) (show 2*x ≠ 0 by positivity)] at le
  have less : log (C*S) ≤ 4*x := by
    change log (C*S) ≤ x + _ at le
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 2*x)]
  apply le_trans _ lo
  linarith only [mul_le_mul_of_nonneg_left less bp.le]

variable {R I J F Ω : Type} [Fintype R] [Fintype I] [Fintype Ω] [Nonempty Ω] [DecidableEq R]

def swapOne (x : R) : Equiv.Perm ((R → Ω) × Ω) where
  toFun := fun (s,t) => (Function.update s x t,s x)
  invFun := fun (s,t) => (Function.update s x t,s x)
  left_inv := by rintro ⟨s,t⟩; simp
  right_inv := by rintro ⟨s,t⟩; simp

theorem moveCoordinate (x : R) (f : Ω → ℝ) (g : (R → Ω) → ℝ)
    (fixed : ∀ s t, g (Function.update s x t) = g s) :
    ∑ s : R → Ω, f (s x)*g s = avg f * ∑ s, g s := by
  have eq := Equiv.sum_comp (swapOne (Ω:=Ω) x) (fun q => f (q.1 x)*g q.1)
  simp only [Fintype.sum_prod_type,swapOne,Equiv.coe_fn_mk,Function.update_self,fixed,
    sum_const,card_univ,nsmul_eq_mul,←sum_mul,←mul_sum] at eq
  rw [avg,div_mul_eq_mul_div,eq_div_iff (poscard Ω).ne']
  linarith only [eq]

theorem independent (x y : R) (ne : x ≠ y) (f g : Ω → ℝ) :
    ∑ s : R → Ω, f (s x)*g (s y) =
      Fintype.card (R → Ω) * avg f * avg g := by
  have h := moveCoordinate x f (fun s => g (s y)) (by
    intro s t; rw [Function.update_of_ne (Ne.symm ne)])
  have q := moveCoordinate y g (fun _ => 1) (by simp)
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul] at q
  rw [h,q]
  ring

theorem independentTables [DecidableEq I] (p : I → ℝ) (map : R → F → Ω → J → I)
    (marginal : ∀ x f j i, ((univ.filter (fun ω => map x f ω j = i)).card:ℝ) =
      Fintype.card Ω * p i) :
    LabelPairs p (fun x f (s : R → Ω) j => map x f (s x) j) := by
  intro x y ne f j i l
  let g := fun (r : R) (k : I) (ω : Ω) => if map r f ω j = k then (1:ℝ) else 0
  have ev (r k) : avg (g r k) = p k := by
    simp only [avg,g,sum_boole,marginal]
    rw [mul_div_cancel_left₀ _ (poscard Ω).ne']
  have eq := independent x y ne (g x i) (g y l)
  rw [ev,ev] at eq
  rw [← eq]
  simp only [card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro s _
  unfold g
  split <;> split <;> split <;> simp_all

#print axioms slopeCeiling
#print axioms independentTables
end BitScale.Sampling
