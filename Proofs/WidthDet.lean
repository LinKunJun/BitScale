import AnalysisBounds
namespace BitScale.Width
open Real Finset Matrix
variable {m : ℕ}

/-- The two standard linear algebra inputs are isolated here. s stores
squared singular values in descending order (zero-based). First identity:
product of singular values = absolute determinant, by the SVD.
Second inequality: Frobenius Eckart--Young--Mirsky for each factorization
of inner dimension q, including the vacuous q ≥ m case.
Reference: Eckart & Young (1936), doi:10.1007/BF02288367;
https://perso.ensta.fr/~mbonnet/ann203_6.pdf#page=21.
No claim about path systems, multiscale error, or graph parameters. -/
def ClassicalSVD (M : Matrix (Fin m) (Fin m) ℤ) :=
  ∃ s : ℕ → ℝ, (∀ i < m, 0 ≤ s i) ∧
    (∀ i j, i ≤ j → j < m → s j ≤ s i) ∧
    ((M.det:ℝ)^2 = ∏ i ∈ range m, s i) ∧
    ∀ q : ℕ, ∀ (u : Fin m → Fin q → ℝ) (v : Fin q → Fin m → ℝ),
      (∑ i ∈ range m, if q ≤ i then s i else 0) ≤
        ∑ a, ∑ b, ((M a b:ℝ) - ∑ k, u a k*v k b)^2

def Approx (M : Matrix (Fin m) (Fin m) ℤ) (q j : ℕ) :=
  ∃ (u : Fin m → Fin q → ℝ) (v : Fin q → Fin m → ℝ),
    ∀ a, (∑ b, ((M a b:ℝ) - ∑ k, u a k*v k b)^2) ≤ 10*(2:ℝ)^j

theorem stair (m J : ℕ) (q : ℕ → ℕ) (last : q J = 0) :
    ∃ h : ℕ → ℕ, (∀ i, h i ≤ J ∧ 2*q (h i) ≤ i) ∧
      ∑ i ∈ range m, h i ≤ 2 * ∑ j ∈ range J, q j := by
  have ex (i : ℕ) : ∃ j, 2*q j ≤ i := ⟨J,by simp [last]⟩
  let h := fun i => Nat.find (ex i)
  have bh (i : ℕ) : h i ≤ J := Nat.find_min' (ex i) (by simp [last])
  refine ⟨h,fun i => ⟨bh i,Nat.find_spec (ex i)⟩,?_⟩
  have size (i : ℕ) : h i = ∑ j ∈ range J, if j < h i then 1 else 0 := by
    have eq : (range J).filter (fun j => j < h i) = range (h i) := by
      ext j; simp only [mem_filter,mem_range]; have := bh i; omega
    rw [sum_boole,eq,card_range,Nat.cast_id]
  have tail (j : ℕ) : ∑ i ∈ range m, (if j < h i then 1 else 0) ≤ 2 * q j := by
    rw [sum_boole,Nat.cast_id,← card_range (2*q j)]
    apply card_le_card
    intro i hi
    apply mem_range.mpr
    exact lt_of_not_ge fun e => (not_le.mpr (mem_filter.mp hi).2) (Nat.find_min' (ex i) e)
  rw [sum_congr (s₂:=range m) rfl (fun i _ => size i),sum_comm,mul_sum]
  exact sum_le_sum fun j _ => tail j

theorem factorialBound (n : ℕ) : (n:ℝ)^n ≤ 4^n * (n.factorial:ℝ) := by
  have up : exp 1 ≤ 4 := by
    have e := log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
    rw [log_inv] at e
    rw [←log_le_log_iff (exp_pos _) (show (0:ℝ)<4 by norm_num),log_exp,
      show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num at *
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ n =>
      let k := n+1
      have pk : 0 < (k:ℝ) := by unfold k; positivity
      have eq : (k:ℝ)+1 = (k:ℝ)*(1/(k:ℝ)+1) := by field_simp; ring
      have g : ((k:ℝ)+1)^k ≤ (k:ℝ)^k * 4 := by
        rw [eq,mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans (pow_le_pow_left₀ (by positivity) (add_one_le_exp (1/(k:ℝ))) k)
        rwa [←exp_natCast_mul,mul_div_cancel₀ _ pk.ne']
      change ((↑(k+1):ℝ)^(k+1)) ≤ 4^(k+1)*((k+1).factorial:ℝ)
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,pow_succ (4:ℝ) k]
      have u : (k:ℝ)^k ≤ 4^k * (k.factorial:ℝ) := ih
      linarith only [mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (k:ℝ)+1),
        mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (k:ℝ)+1)]

theorem spectrum {s : ℕ → ℝ} (pos : ∀ i < m, 0 ≤ s i)
    (mono : ∀ i j, i ≤ j → j < m → s j ≤ s i)
    {i j q : ℕ} (hi : i < m) (size : 2*q ≤ i)
    (cost : (∑ k ∈ range m, if q ≤ k then s k else 0) ≤ (m:ℝ)*(10*2^j)) :
    ((i:ℝ)+1)*s i ≤ (20*m:ℝ)*2^j := by
  let T := range (i+1) \ range q
  have sub : T ⊆ range m := fun k hk => mem_range.mpr
    (lt_of_lt_of_le (mem_range.mp (mem_sdiff.mp hk).1) hi)
  have cards : (T.card:ℝ) + q = (i:ℝ)+1 := by
    have h := card_sdiff_of_subset (show range q ⊆ range (i+1) from
      range_mono (by omega))
    rw [card_range,card_range] at h
    exact_mod_cast (show T.card + q = i+1 by unfold T; omega)
  have lower : (∑ _ ∈ T, s i) ≤ ∑ k ∈ range m, if q ≤ k then s k else 0 := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (by
      intro k hk _; split; exact pos _ (mem_range.mp hk); exact le_rfl))
    apply sum_le_sum
    intro k hk
    simp only [T,mem_sdiff,mem_range] at hk
    rw [ite_eq_left (by omega : q ≤ k)]
    exact mono k i (by omega) hi
  rw [sum_const,nsmul_eq_mul] at lower
  have u : (i:ℝ)+1 ≤ 2*T.card := by linarith [show (2:ℝ)*q ≤ i by exact_mod_cast size]
  linarith only [lower,cost,mul_le_mul_of_nonneg_right u (pos i hi)]
end BitScale.Width
namespace BitScale.Width
open Finset Matrix
variable {m : ℕ}

theorem determinant (M : Matrix (Fin m) (Fin m) ℤ) (J : ℕ) (q : ℕ → ℕ)
    (svd : ClassicalSVD M) (last : q J = 0) (approx : ∀ j ≤ J, Approx M (q j) j) :
    |M.det| ≤ (2:ℤ)^(4*m + ∑ j ∈ range J, q j) := by
  obtain ⟨s,pos,mono,prod,ey⟩ := svd
  obtain ⟨h,bh,budget⟩ := stair m J q last
  have each (i : ℕ) (hi : i ∈ range m) :
      ((i:ℝ)+1)*s i ≤ 20*m*2^(h i) := by
    obtain ⟨u,v,err⟩ := approx _ (bh i).1
    apply spectrum pos mono (mem_range.mp hi) (bh i).2
    apply (ey _ u v).trans
    simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_card_nsmul univ _ _ (fun a _ => err a))
  have p := prod_le_prod₀ (fun i hi => mul_nonneg (by positivity) (pos i (mem_range.mp hi))) each
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_range,prod_pow_eq_pow_sum,←prod] at p
  have fact : (∏ i ∈ range m, ((i:ℝ)+1)) = (m.factorial:ℝ) := by
    exact_mod_cast prod_range_add_one_eq_factorial m
  rw [fact,mul_pow] at p
  have fp : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have est : |(M.det:ℝ)| ≤ (2:ℝ)^(4*m + ∑ j ∈ range J, q j) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,pow_add,mul_pow,←pow_mul,←pow_mul]
    apply le_of_mul_le_mul_left _ fp
    apply p.trans
    have h₁ : (20:ℝ)^m * (m:ℝ)^m ≤ m.factorial * 2^(4*m*2) := by
      apply (mul_le_mul_of_nonneg_left (factorialBound m) (by positivity : 0 ≤ (20:ℝ)^m)).trans
      rw [←mul_assoc,←mul_pow,show 4*m*2=8*m by omega,pow_mul,mul_comm (m.factorial:ℝ)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) fp.le
    rw [←mul_assoc]
    have h₂ : (2:ℝ)^(∑ i ∈ range m, h i) ≤ 2^((∑ j ∈ range J,q j)*2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
  exact_mod_cast est

theorem geometric (q : ℕ → ℕ) (a d k : ℕ)
    (bound : ∀ i, q i * 2^i ≤ a) :
    (∑ j ∈ range k, q (d+j))*2^d + q (d+k)*2^d ≤ 2*a := by
  induction k generalizing d with
  | zero => simp; exact (bound d).trans (by omega)
  | succ k ih =>
    rw [sum_range_succ',Nat.add_zero]
    have e := ih (d+1)
    rw [pow_succ] at e
    have eq : (fun i => q (d+(i+1))) = (fun i => q (d+1+i)) := by
      funext i; congr 1; omega
    rw [eq,show d+(k+1)=d+1+k by omega]
    linarith only [e,bound d]

theorem rankSum (q : ℕ → ℕ) (a m J D : ℕ)
    (rank : ∀ i, q i ≤ m) (bound : ∀ i, q i * 2^i ≤ a) (start : a ≤ m*2^D) :
    (∑ j ∈ range J, q j) ≤ m*(D+2) := by
  have top : ∑ j ∈ range D, q j ≤ D*m := by
    simpa using sum_le_card_nsmul (range D) q m (fun i _ => rank i)
  have tail : ∑ j ∈ range J, q (D+j) ≤ 2*m := by
    apply le_of_mul_le_mul_right _ (show 0 < 2^D by positivity)
    linarith only [geometric q a D J bound,start,show 0 ≤ q (D+J)*2^D by omega]
  apply (sum_le_sum_of_subset (range_mono (show J ≤ D+J by omega)) (f:=q)).trans
  rw [sum_range_add]
  linarith

theorem scaleChoice (m a : ℕ) (hm : 0 < m) :
    a ≤ m * 2^((a/m).log2+1) := by
  have b := Nat.lt_log2_self (n:=a/m)
  rw [Nat.mul_comm m]
  exact le_of_lt ((Nat.div_lt_iff_lt_mul hm).mp b)

#print axioms determinant
#print axioms rankSum
end BitScale.Width
