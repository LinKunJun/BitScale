import WidthMain
import GateConvert

namespace BitScale.Width
open Finset Real Matrix KleinSwap
variable {m n t : ℕ} {G : Fin n → Fin n → Prop}

theorem bitsOrder (hm : 0 < m) :
    (exactBits m n t : ℝ) ≤ 28 * (m:ℝ) * log (2+((t:ℝ)+1)^2*n/m) := by
  let x := (m + 32*(t+1)^2*n)/m
  let r := 2+((t:ℝ)+1)^2*n/m
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  have xx : 0 < x := (Nat.div_pos (by omega) hm)
  have xr : (x:ℝ) ≤ 2^5*r := by
    have s : (m:ℝ)*(x:ℝ) ≤ m + 32*((t:ℝ)+1)^2*n := by
      exact_mod_cast (show m*x ≤ m + 32*(t+1)^2*n from Nat.mul_div_le _ _)
    apply le_of_mul_le_mul_left _ pm
    unfold r
    rw [mul_left_comm (m:ℝ) ((2:ℝ)^5),mul_add (m:ℝ),mul_div_cancel₀ _ pm.ne']
    linarith
  have two : 2 ≤ r := le_add_of_nonneg_right (by positivity)
  have base : (1:ℝ)/2 ≤ log 2 := by
    have g := log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
    rw [log_inv] at g
    linarith
  have hi := log_le_log (by norm_num : (0:ℝ)<2) two
  have g : (x.log2:ℝ) * log 2 ≤ 5 * log 2 + log r := by
    have t : (2:ℝ)^x.log2 ≤ x := by exact_mod_cast Nat.log2_self_le xx.ne'
    have k := log_le_log (by positivity) (t.trans xr)
    rw [log_pow, log_mul (by norm_num) (by linarith : r ≠ 0),log_pow] at k
    norm_num at k
    exact k
  have e : (x.log2:ℝ) ≤ 12 * log r := by
    linarith only [g,hi,mul_le_mul_of_nonneg_left base (by positivity : 0 ≤ (x.log2:ℝ))]
  have z : (x.log2:ℝ)+8 ≤ 28 * log r := by linarith
  have p1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  change (((m*(x.log2+7)+1:ℕ):ℝ)) ≤ 28 * (m:ℝ) * log r
  push_cast
  linarith only [mul_le_mul_of_nonneg_left z pm.le,p1]

/-- Theorem 3.1, treewidth and fixed-width upper bounds. The supplied
SVD facts are isolated in WidthDet.lean. No topology-specific hypothesis
apart from a rooted tree decomposition with bag size at most t+1. -/
theorem treewidthUpper [DecidableRel G] (hw : TreeDecomposition G t)
    (w : Edge (Fin n) → ℝ) (pos : ∀ u v, G u v → 0 < w (u,v))
    (sz : Fintype.card {a : Arcs n // G a.1 a.2} = m)
    (hm : 0 < m) (svd : ∀ M : Matrix (Fin m) (Fin m) ℤ, ClassicalSVD M) :
    ∃ (W : Edge (Fin n) → ℤ) (bits : ℕ),
      Fits G W bits ∧ (bits:ℝ) ≤ 28 * (m:ℝ) * log (2+((t:ℝ)+1)^2*n/m) ∧
      bits ≤ (16*(t+1)+32*(t+1)^2)*n+1 ∧
      ∀ s u p, Optimal G w s u p ↔ Optimal G W s u p := by
  obtain ⟨W,ok,_,pres⟩ := widthProfile (toWidth hw) w pos sz hm svd
  have cap : m ≤ 2*(t+1)*n := by simpa [sz] using sparseWidth (toWidth hw)
  exact ⟨W,exactBits m n t,ok,bitsOrder hm,fixedBound cap,pres⟩
#print axioms bitsOrder
#print axioms treewidthUpper
end BitScale.Width
