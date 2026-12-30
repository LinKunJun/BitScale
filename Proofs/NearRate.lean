import DigitsPeak
import Interpolation
namespace BitScale.Digits
open Real
def reserve (A b : ℕ) := 2^(b*b+A*b)

theorem pickBudget (A n : ℕ) (h : reserve A 2 ≤ n) :
    ∃ b ≥ 2, reserve A b ≤ n ∧ n < reserve A (b+1) := by
  have ex : ∃ i : ℕ, 2 ≤ i ∧ n < reserve A i := by
    refine ⟨n+2,by omega,?_⟩
    unfold reserve
    exact lt_of_le_of_lt (by nlinarith : n ≤ (n+2)*(n+2)+A*(n+2)) (Nat.lt_two_pow_self)
  obtain ⟨lo,hi⟩ := Nat.find_spec ex
  have lt : 2 < Nat.find ex := by
    by_contra! z
    rw [show Nat.find ex = 2 by omega] at hi
    omega
  refine ⟨Nat.find ex-1,by omega,le_of_not_gt fun bad =>
    Nat.find_min ex (by omega : Nat.find ex-1 < Nat.find ex) ⟨by omega,bad⟩,?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

theorem dyadicBits (b bits : ℕ) (h : 2 ≤ b)
    (fit : ((K b+1)/2)*((K b+1)/2-1) < bits) :
    2^(2*(b*b)) ≤ 16*bits := by
  have z : 4 ≤ K b := by
    unfold K;rw [←pow_mul];exact Nat.pow_le_pow_right (by decide : 0<2) (by nlinarith : 2 ≤ b*b)
  have r : 2^(2*(b*b)) = (K b)^2 := by unfold K;rw [←pow_mul,←pow_mul,mul_comm 2,mul_assoc]
  rw [r]
  have a : K b ≤ 4*((K b+1)/2-1) := by omega
  nlinarith [Nat.mul_le_mul a a,Nat.sub_le ((K b+1)/2) 1,
    Nat.mul_le_mul_right ((K b+1)/2-1) (Nat.sub_le ((K b+1)/2) 1)]
#print axioms dyadicBits

theorem fitsReserve {b C : ℕ} {D : Finset ℕ} (h : 2 ≤ b)
    (size : D.card ≤ C*((K b).log2+2)^2) :
    Fintype.card (V b D) ≤ reserve (200+2*C) b := by
  apply (budget size).trans
  have u : 172+2*C ≤ 2^(172+2*C) := Nat.lt_two_pow_self.le
  apply (Nat.mul_le_mul_right (2^(12*b+9)) (Nat.mul_le_mul_right (K b) u)).trans
  unfold K reserve
  rw [←pow_mul,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem nearPenalty {A b n bits : ℕ} (h : 2 ≤ b) (lo : reserve A b ≤ n)
    (hi : n < reserve A (b+1)) (fit : ((K b+1)/2)*((K b+1)/2-1) < bits) :
    (n:ℝ)^2 * exp (-((4*(A:ℝ)+10)*2)*√(log n)) ≤ bits := by
  have p : 0 < n := lt_of_lt_of_le (by unfold reserve;positivity) lo
  have q : 0 < bits := by omega
  have low := log_le_log (by unfold reserve; positivity : (0:ℝ)<reserve A b)
    (Nat.cast_le.mpr lo)
  have high := log_le_log (by positivity : (0:ℝ)<n) (Nat.cast_le.mpr hi.le)
  have bit := log_le_log (by positivity : (0:ℝ)<↑(2^(2*(b*b)):ℕ))
    (Nat.cast_le.mpr (dyadicBits b bits h fit))
  unfold reserve at low high
  push_cast at low high bit
  rw [log_pow] at low high bit
  rw [log_mul (by norm_num) (by positivity)] at bit
  push_cast at low high bit
  have hb : (2:ℝ) ≤ b := by exact_mod_cast h
  obtain ⟨l,u⟩ := Interpolation.logTwo
  have sq : (b:ℝ)^2 / 2 ≤ log n := by
    nlinarith only [low,mul_le_mul_of_nonneg_left l
      (show (0:ℝ) ≤ (b:ℝ)*b+A*b by positivity),show (0:ℝ) ≤ (A:ℝ)*b by positivity]
  have root : (b:ℝ) ≤ 2*√(log n) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ log (n:ℝ) by linarith [sq_nonneg (b:ℝ)]),
      Real.sqrt_nonneg (log (n:ℝ))]
  have log16 : log 16 ≤ 4 := by
    rw [show (16:ℝ)=2^(4:ℕ) by norm_num,log_pow];norm_num;linarith
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp]
  push_cast
  have pen := mul_le_mul_of_nonneg_left root (by positivity : (0:ℝ) ≤ 4*(A:ℝ)+10)
  have err := mul_le_mul_of_nonneg_left u
    (by positivity : (0:ℝ) ≤ 4*(b:ℝ)+2+2*(A:ℝ)*b+2*A)
  linarith only [pen,err,high,bit,log16,hb,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) A)]
#print axioms nearPenalty
end BitScale.Digits
