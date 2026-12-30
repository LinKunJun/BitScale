import InterpolationDigits
namespace BitScale.Interpolation
open Real Projected
open scoped Classical
noncomputable section

def dimension (b : ℕ) := ⌊√(log b/log 2)⌋₊
def target (b Q : ℕ) [NeZero Q] : ℕ :=
  let d := dimension b
  ((Fintype.card (Word b Q))^d * ((allowed b Q).card^d - 8^d))/(8^d)^2

theorem bitLower {b Q : ℕ} [NeZero Q] (hb : 32 ≤ b) (hq : b ≤ Q) :
    1 ≤ target b Q ∧ (2*level b-20)*scale b ≤ log (target b Q) := by
  let P := Fintype.card (Word b Q)
  let q := (allowed b Q).card
  have b4 : 4 ≤ b := by omega
  obtain ⟨dl,l,bd,ds,_,_⟩ := levels b b4
  have d1 : 1 ≤ dimension b := by exact_mod_cast (show (1:ℝ) ≤ ↑(dimension b) from dl)
  have fb : 32 ≤ b.factorial := hb.trans (Nat.self_le_factorial b)
  have ql : 32 ≤ q :=
    fb.trans ((show b.factorial ≤ b.factorial^b by
      simpa using Nat.pow_le_pow_right (Nat.factorial_pos b) (show 1 ≤ b by omega)).trans (many hq))
  have pl : 32 ≤ P := ql.trans (Finset.card_le_univ _)
  obtain ⟨pos,bo⟩ := floorLoss P q (dimension b) d1 pl ql
  refine ⟨pos,le_trans ?_ bo⟩
  change _ ≤ level b*(log P+log q) - (2*level b*log 8 + log 4)
  have a : scale b ≤ log P := logBase b4 hq
  have g : scale b - (b:ℝ)^2 ≤ log q := logAllowed hq
  have sc : 1 ≤ scale b := by
    unfold scale
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))) l
  have bl : level b ≤ scale b := by
    have c : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    unfold scale; nlinarith only [bd,c,mul_le_mul_of_nonneg_left l (sq_nonneg (b:ℝ))]
  have z : level b * (b:ℝ)^2 ≤ 2*scale b := by
    unfold scale; linarith only [mul_le_mul_of_nonneg_right ds (sq_nonneg (b:ℝ))]
  have f := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)
  linarith only [sc,bl,z,mul_le_mul_of_nonneg_left a (zero_le_one.trans dl),
    mul_le_mul_of_nonneg_left g (zero_le_one.trans dl),
    mul_le_mul_of_nonneg_left f (zero_le_one.trans dl),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

-- Removing the subsequence with the actual integer floor from Table 2.
theorem fullRate (Q : ℕ → ℕ) [∀ b, NeZero (Q b)] (h : ∀ b ≥ 32, b ≤ Q b)
    (C : ℝ) (hc : 20 ≤ C) (B : ℕ) (hB : 32 ≤ B)
    (N : ℕ → ℕ) (size : ∀ b ≥ B, log (N b) ≤ envelope C b)
    (n : ℕ) (hn : 1 ≤ n) (large : envelope C B ≤ log n) :
    ∃ b ≥ B, N b ≤ n ∧
      (n:ℝ)^2 * exp (-((25*C+80)*(12*C+43))*log n / √(log (log n))) ≤ target b (Q b) := by
  have digits (b) (hb : B ≤ b) : (2*level b-C)*scale b ≤ log (target b (Q b)) := by
    have p : 32 ≤ b := hB.trans hb
    exact (mul_le_mul_of_nonneg_right (by linarith : 2*level b-C ≤ 2*level b-20)
      (scalePos b (by omega)).le).trans (bitLower p (h b p)).2
  obtain ⟨b,le,env,cost⟩ := interpolate C (by linarith) B (by omega)
    (fun b => log (target b (Q b))) digits (log n) large
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have pp : (0:ℝ) < target b (Q b) := by
    exact_mod_cast (bitLower (hB.trans le) (h b (hB.trans le))).1
  refine ⟨b,le,?_,?_⟩
  · by_cases e : N b = 0
    · omega
    have g := (log_le_log_iff (show (0:ℝ)<N b by positivity) pn).mp ((size b le).trans env)
    exact_mod_cast g
  · apply (log_le_log_iff (by positivity) pp).mp
    rw [log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp,neg_mul,neg_div]
    norm_num
    exact sub_le_iff_le_add.mp cost
#print axioms fullRate
end
end BitScale.Interpolation

namespace BitScale.Interpolation
open Real Projected
open scoped Classical
variable {b Q : ℕ}

theorem sizeBound [NeZero Q] (large : 32 ≤ b) (lower : b ≤ Q)
    (K : ℝ) (kp : 1 ≤ K)
    (modulus : log Q ≤ log b + K*level b)
    (N : ℕ) (size : log N ≤ (level b+6)*log (Fintype.card (Word b Q):ℝ)+K*level b) :
    log N ≤ envelope (40*K+20) b := by
  obtain ⟨dl,l,db,ds,_,_⟩ := levels b (by omega)
  have bp : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have bs : (1:ℝ) ≤ (b:ℝ)^2 := by nlinarith
  have sq : level b^2 ≤ 2*log b := by
    have t : level b ≤ √(log b / log 2) := Nat.floor_le (sqrt_nonneg _)
    have p : 0 < log 2 := lt_of_lt_of_le (by norm_num) logTwo.1
    have v := pow_le_pow_left₀ (zero_le_one.trans dl) t 2
    rw [sq_sqrt (div_nonneg (zero_le_one.trans l) p.le)] at v
    linarith only [(le_div_iff₀ p).mp v,mul_le_mul_of_nonneg_right logTwo.1 (sq_nonneg (level b))]
  have a : (level b + 6) * (K*level b) ≤ 14*K*log b := by
    linarith only [mul_le_mul_of_nonneg_left sq (zero_le_one.trans kp),
      mul_le_mul_of_nonneg_left ds (zero_le_one.trans kp)]
  have z := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ (b:ℝ)^2+1 by positivity)
  have w := mul_le_mul_of_nonneg_left modulus (show 0 ≤ (level b+6)*((b:ℝ)^2+1) by
    apply mul_nonneg _ (by positivity);linarith)
  have t : level b * log b ≤ (b:ℝ)^2 * log b :=
    mul_le_mul_of_nonneg_right (by nlinarith) (zero_le_one.trans l)
  have h : log b ≤ (b:ℝ)^2*log b := by
    linarith only [mul_le_mul_of_nonneg_right bs (zero_le_one.trans l)]
  rw [logWord] at size
  unfold envelope scale
  linarith only [size,w,z,t,h,mul_le_mul_of_nonneg_left h (zero_le_one.trans kp),
    mul_le_mul_of_nonneg_left ds (zero_le_one.trans kp),
    mul_nonneg (zero_le_one.trans kp) (zero_le_one.trans l),
    mul_nonneg (sq_nonneg (b:ℝ)) (zero_le_one.trans l)]

theorem rateOfBudget (Q N : ℕ → ℕ) [∀ b, NeZero (Q b)]
    (h : ∀ b ≥ 32, b ≤ Q b)
    (K : ℝ) (kp : 1 ≤ K) (B : ℕ) (hB : 32 ≤ B)
    (modulus : ∀ b ≥ B, log (Q b) ≤ log b + K*level b)
    (size : ∀ b ≥ B, log (N b) ≤ (level b+6)*log (Fintype.card (Word b (Q b)):ℝ)+K*level b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → envelope (40*K+20) B ≤ log n →
      ∃ b ≥ B, N b ≤ n ∧ (n:ℝ)^2 * exp (-C*log n/√(log (log n))) ≤ target b (Q b) := by
  have pos := zero_lt_one.trans_le kp
  refine ⟨(25*(40*K+20)+80)*(12*(40*K+20)+43),by positivity,fun n hn large => ?_⟩
  exact fullRate Q h _ (by linarith : (20:ℝ) ≤ 40*K+20) B hB N
    (fun b hb => sizeBound (hB.trans hb) (h _ (hB.trans hb)) K kp (modulus b hb)
      (N b) (size b hb)) n hn large
#print axioms rateOfBudget
end BitScale.Interpolation
