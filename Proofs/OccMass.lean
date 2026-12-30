import Occ
import BlockTriMass

namespace BitScale.Occ
open Real Finset Matrix Rotation Minor
noncomputable section
variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]
variable {b p k : ℕ}

omit [Fintype I] [DecidableEq I] [DecidableEq G] in
theorem logDiscount (a : I → G → ℕ) (l : List G) (i : I) (_bp : 0 < (b:ℝ)) :
    log (discount a b l i) = -4*(collisions a i l : ℝ)*log b := by
  unfold discount
  rw [log_inv,log_pow,Nat.cast_mul,Nat.cast_ofNat];ring

/-- Normalization by the product of the child minor masses. -/
def prob (M : Family b p) (k : ℕ) (t : Table b p k) :=
  selectionMass M t / ∏ j, Z k (M j)

theorem prob_sum (M : Family b p) (pos : ∀ j, 0 < Z k (M j)) :
    (∑ t, prob M k t) = 1 := by
  simp only [prob,div_eq_mul_inv,←sum_mul,selectionMass_sum]
  exact mul_inv_cancel₀ (prod_pos fun i _ => pos i).ne'

theorem prob_nonneg (M : Family b p) (pos : ∀ j, 0 < Z k (M j)) (t : Table b p k) :
    0 ≤ prob M k t := div_nonneg (selectionMass_nonneg _ _) (prod_pos fun i _ => pos i).le

theorem prob_positive (M : Family b p) (pos : ∀ j, 0 < Z k (M j)) (f : Table b p k → ℝ) :
    0 < ∑ t, prob M k t * exp (f t) := by
  have ex : ∃ t, 0 < prob M k t := by
    by_contra! fail
    have z := sum_nonpos (s:=univ) (fun i _ => fail i)
    rw [prob_sum M pos] at z
    exact (not_lt.mpr z) one_pos
  obtain ⟨i,h⟩ := ex
  exact sum_pos' (fun j _ => mul_nonneg (prob_nonneg M pos j) (exp_pos _).le)
    ⟨i,mem_univ _,mul_pos h (exp_pos _)⟩

/-- Child choices retained by the block lower-triangular embedding. -/
def Selected (M : Family b p) (k : ℕ) (lam : Blocks b p → ℝ)
    (W : Matrix (Blocks b p) (Blocks b p) ℂ) (occ : Finset (Blocks b p) → I) : Prop :=
  ∀ i, (∑ t : Table b p k with occ (rows t) = i, selectionMass M t * exp (gain lam t)) ≤
       occupied W occ (k*b) i

theorem massBound (M : Family b p) (k : ℕ) (lam : Blocks b p → ℝ)
    (W : Matrix (Blocks b p) (Blocks b p) ℂ) (occ : Finset (Blocks b p) → I)
    (selected : Selected M k lam W occ) (pos : ∀ j, 0 < Z k (M j))
    (r : I → ℝ) (rp : ∀ i, 0 < r i) :
    let f := fun t : Table b p k => gain lam t + log (r (occ (rows t)))
    (∏ j, Z k (M j)) * (∑ t, prob M k t * exp (f t)) ≤
    ∑ i, r i * occupied W occ (k*b) i := by
  intro f
  have pv := (prod_pos (s:=univ) (fun i _ => pos i)).ne'
  rw [mul_sum,←sum_fiberwise univ (fun t : Table b p k => occ (rows t))]
  apply sum_le_sum
  intro i _
  apply le_trans _ (mul_le_mul_of_nonneg_left (selected i) (rp i).le)
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro t ht
  have e := (mem_filter.mp ht).2
  unfold f prob
  rw [e,exp_add,exp_log (rp i),←mul_assoc,mul_div_cancel₀ _ pv]
  ring

theorem posParent (M : Family b p) (k : ℕ) (lam : Blocks b p → ℝ)
    (W : Matrix (Blocks b p) (Blocks b p) ℂ) (occ : Finset (Blocks b p) → I)
    (selected : Selected M k lam W occ) (pos : ∀ j, 0 < Z k (M j)) : 0 < Z (k*b) W := by
  have h := massBound M k lam W occ selected pos (fun _ => 1) (fun _ => one_pos)
  simp only [one_mul,occupied_sum] at h
  exact lt_of_lt_of_le (mul_pos (prod_pos (fun i _ => pos i)) (prob_positive M pos _)) h

theorem recurse (n : G → ℕ) (a : I → G → ℕ)
    (A : Mask G → Matrix (Blocks b p) (Blocks b p) ℂ)
    (occ : Finset (Blocks b p) → I) (bp : 0 < (b:ℝ)) (big : 10000000 ≤ log b)
    (M : Family b p) (k : ℕ) (lam : Blocks b p → ℝ)
    (selected : Selected M k lam (A (fun _ => none)) occ) (pos : ∀ j, 0 < Z k (M j))
    (slices : ∀ σ g, σ g = none → ∀ i, Slice (n g) (a i g) b (occupied (A σ) occ (k*b) i)
      (fun v => occupied (A (Function.update σ g (some v))) occ (k*b) i))
    (l : List G) (nd : l.Nodup) :
    (∑ j, log (Z k (M j))) +
      (∑ t : Table b p k, prob M k t * (gain lam t - 4 * (collisions a (occ (rows t)) l:ℝ) * log b)) ≤
       draws n l (fun ω => log (Z (k*b) (A ω))) (fun _ => none) := by
  let r := discount a b l
  have rp (i : I) := positiveDiscount a b bp l i
  have init := posParent M k lam _ occ selected pos
  have upper := occupancy n a A occ (k*b) bp big slices l nd init
  let f := fun t : Table b p k => gain lam t + log (r (occ (rows t)))
  have pv : 0 < ∏ j, Z k (M j) := prod_pos (fun i _ => pos i)
  have pp := prob_positive M pos f
  have le := log_le_log (mul_pos pv pp) (massBound M k lam _ occ selected pos r rp)
  rw [log_mul pv.ne' pp.ne',log_prod (fun j _ => (pos j).ne')] at le
  apply le_trans _ (le.trans upper)
  apply add_le_add le_rfl
  have z := weighted univ (prob M k) f (fun t _ => prob_nonneg M pos t) (prob_sum M pos)
  apply le_trans _ z
  apply le_of_eq
  apply sum_congr rfl
  intro t _
  unfold f r
  rw [logDiscount a l _ bp]
  ring

#print axioms recurse
end
end BitScale.Occ
