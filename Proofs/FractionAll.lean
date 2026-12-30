import SnakeHard
import FractionModulus
import BitUpper
namespace BitScale.Snake
open Projected Sampling Interpolation Real Finset Filter
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

theorem fixedDigit (bern : MatrixInput) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1)
    (b Q : ℕ) [NeZero Q] (hb : 64 ≤ b) (hq : b ≤ Q)
    (even : 2 ∣ Q) (modOK : 2*reps (dimension b) δ*b < Q) :
    ∃ n : ℕ, Barrier n (target b Q) δ ∧
      log n ≤ (level b+6)*log (Fintype.card (Word b Q))+(20*overhead δ)*level b := by
  classical
  have q2 : 2 ≤ Q := by omega
  letI : Fact (1<Q) := ⟨q2⟩
  have bp := (bitLower (by omega : 32 ≤ b) hq).1
  have fb : 64 ≤ b.factorial := hb.trans (Nat.self_le_factorial b)
  have ql : 64 ≤ (allowed b Q).card :=
    fb.trans ((show b.factorial ≤ b.factorial^b by
      simpa using Nat.pow_le_pow_right (Nat.factorial_pos b) (by omega : 1 ≤ b)).trans (many hq))
  let Z := Balanced (b:=b) (Q:=Q)
  have c : Fintype.card {x // Z x} = (allowed b Q).card := by
    unfold allowed Z;rw [Fintype.card_subtype]
  letI : Nonempty {x // Z x} := Fintype.card_pos_iff.mp (by rw [c];omega)
  have hp : 64 ≤ Fintype.card (Front b Q)*Q :=
    ql.trans ((card_le_univ _).trans_eq ((Fintype.card_congr
      (Equiv.ofBijective _ (keyBij (b:=b) (Q:=Q)))).trans (Fintype.card_fin _)))
  have hn : 64 ≤ Fintype.card (Prefix b Q)*2 := by
    have e := Fintype.card_congr (Equiv.ofBijective _ (assembled (b:=b) q2))
    rw [Fintype.card_prod,Fintype.card_fin] at e
    rw [e];exact ql.trans_eq c.symm
  obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero (show dimension b ≠ 0 by
    have := dpos b (by omega);omega)
  have two := repsTwo (dimension b) hd hu
  obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : reps (dimension b) δ ≠ 0)
  rw [ek] at modOK
  change dimension b = d+1 at ed
  change reps (dimension b) δ = k+1 at ek
  have ex : target b Q*(8^(d+1))^2 ≤ Fintype.card (Word b Q)^(d+1)*
      (Fintype.card {x // Z x}^(d+1)-8^(d+1)) := by
    rw [c,←ed];exact Nat.div_mul_le_self _ _
  have lay : k+1 = layers (d+1) δ := by rw [←ed];exact ek.symm
  have z := snakeHard bern wordKey keyInj parity Z hp hn (wordPairs even)
    (translated q2 even) (digitRigidity b Q _ (by omega) modOK) balancedTransitive
    (by omega) lay hd hu bp ex
  rw [←ed] at z
  exact z

theorem generalFraction (bern : MatrixInput) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, Barrier n t δ ∧
      (n:ℝ)^2 * exp (-C*log n/√(log (log n))) ≤ t := by
  classical
  have all (b : ℕ) (hb : 64 ≤ b) := fixedDigit bern hd hu b (modulus δ b) hb (modLower δ b)
    (by unfold modulus;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)
    (by
      unfold modulus
      rw [max_eq_right (by omega : 1 ≤ b)]
      have h := repsTwo (dimension b) hd hu
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  choose N good using all
  let M := fun b => if h : 64 ≤ b then N b h else 1
  have p : 1 ≤ 20*overhead δ := by unfold overhead;linarith [log_neg hd hu]
  obtain ⟨C,pos,h⟩ := rateOfBudget (modulus δ) M (fun b _ => modLower δ b) _ p 64
    (by decide) (modLog hd hu) (fun b hb => by unfold M;rw [dite_eq_left hb];exact (good b hb).2)
  refine ⟨C,pos,?_⟩
  have l := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,l.eventually (eventually_ge_atTop
    (envelope (40*(20*overhead δ)+20) 64))] with n hn high
  obtain ⟨b,hb,bound,rate⟩ := h n hn high
  unfold M at bound
  rw [dite_eq_left hb] at bound
  obtain ⟨U,J,fu,fj,c,r⟩ := (good b hb).1
  exact ⟨_,⟨U,J,fu,fj,c.trans bound,r⟩,rate⟩
#print axioms generalFraction
#print axioms BitScale.allPairsUpper
end BitScale.Snake
