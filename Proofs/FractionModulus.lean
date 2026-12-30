import FractionEnvelope
import SnakeBudget
namespace BitScale.Snake
open Projected Projected.Array Sampling Interpolation Real
open scoped Classical
noncomputable section
def reps (d : ℕ) (δ : ℝ) := ⌊4/((epsilon (Rows d) (Cells d) d)^2*δ)⌋₊+1
def modulus (δ : ℝ) (b : ℕ) := 8*reps (dimension b) δ * max 1 b
instance (δ : ℝ) (b : ℕ) : NeZero (modulus δ b) := ⟨by unfold modulus reps;positivity⟩
theorem repsTwo (d : ℕ) {δ : ℝ} (hp : 0 < δ) (hu : δ < 1) : 2 ≤ reps d δ := by
  have a : (1:ℝ) ≤ (Fintype.card (Rows d):ℝ)+Fintype.card (Cells d) := by
    exact_mod_cast (show 1 ≤ Fintype.card (Rows d)+Fintype.card (Cells d) by rw [totals];omega)
  have p : 0 < epsilon (Rows d) (Cells d) d := by
    have v : (0:ℝ) < (Fintype.card (Rows d):ℝ)+Fintype.card (Cells d) := by linarith
    unfold epsilon;positivity
  have e : epsilon (Rows d) (Cells d) d ≤ 1 := by
    unfold epsilon
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) _ |>.trans (by simp)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))) a
  have z : 1 ≤ 4/((epsilon (Rows d) (Cells d) d)^2*δ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h : (epsilon (Rows d) (Cells d) d)^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h hp.le]
  exact Nat.succ_le_succ (Nat.le_floor (by simpa using z))
theorem dpos (b : ℕ) (h : 4 ≤ b) : 1 ≤ dimension b := by
  exact_mod_cast (show 1 ≤ (dimension b:ℝ) from (levels b h).1)
theorem modLower (δ : ℝ) (b : ℕ) : b ≤ modulus δ b := by
  unfold modulus
  exact (le_max_right 1 b).trans (Nat.le_mul_of_pos_left _ (by unfold reps;positivity))
theorem modLog {δ : ℝ} (hp : 0 < δ) (hu : δ < 1) (b : ℕ) (hb : 64 ≤ b) :
    log (modulus δ b) ≤ log b + (20*overhead δ)*level b := by
  let d := dimension b
  have hd := dpos b (by omega)
  have ha : (1:ℝ) ≤ (Fintype.card (Rows d):ℝ)+Fintype.card (Cells d) := by
    exact_mod_cast (show 1 ≤ Fintype.card (Rows d)+Fintype.card (Cells d) by rw [totals];omega)
  have c := (layerBound (R:=reps d δ) hd ha (tagBound d hd) hp hu rfl).2.1
  have u : 1 ≤ overhead δ := by unfold overhead;linarith [log_neg hp hu]
  have le := (levels b (by omega)).1
  change log (reps d δ) ≤ overhead δ*level b at c
  unfold modulus
  rw [max_eq_right (by omega : 1 ≤ b),Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  have rp : 0 < (reps d δ:ℝ) := by unfold reps;positivity
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) rp.ne']
  have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  linarith only [c,e,one_le_mul_of_one_le_of_one_le u le]
#print axioms modLog
end
end BitScale.Snake
