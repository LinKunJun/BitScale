import Interpolation
import Projected

namespace BitScale.Interpolation
open Projected Real Finset
open scoped Classical
variable {b Q : ℕ}
def shuffle (f : Fin b → Equiv.Perm (Fin b)) : Equiv.Perm (Digits b) :=
  ⟨fun x => (f x.2 x.1,x.2),fun x => ((f x.2).symm x.1,x.2),
   by intro x; simp,by intro x; simp⟩

noncomputable def allowed (b Q : ℕ) [NeZero Q] :=
  (univ : Finset (Word b Q)).filter Balanced

theorem many [NeZero Q] (l : b ≤ Q) :
    (b.factorial)^b ≤ (allowed b Q).card := by
  let f := fun a : Fin b → Equiv.Perm (Fin b) => fun i : Option (Digits b) =>
    (match i with | none => (0:ZMod Q) | some k => ((shuffle a k).1.val : ZMod Q))
  have e (a) (k : Digits b) : (f a (some k)).val = (a k.2 k.1).val :=
    ZMod.val_natCast_of_lt (lt_of_lt_of_le (a k.2 k.1).isLt l)
  have mem (a) : f a ∈ allowed b Q := by
    apply mem_filter.mpr
    exact ⟨mem_univ _,Or.inl (by simp [f]),shuffle a,e a⟩
  let g : (Fin b → Equiv.Perm (Fin b)) → ↥(allowed b Q) := fun a => ⟨f a,mem a⟩
  have inj : Function.Injective g := by
    intro a a' h
    have eq : f a = f a' := congrArg Subtype.val h
    funext j
    apply Equiv.ext
    intro i
    apply Fin.ext
    exact (e a (i,j)).symm.trans ((congrArg (fun u : Word b Q => (u (some (i,j))).val) eq).trans (e a' (i,j)))
  simpa [Fintype.card_fun,Fintype.card_perm] using Fintype.card_le_of_injective g inj

theorem logFactorial (b : ℕ) : (b:ℝ)*log b - b ≤ log (b.factorial:ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos b).ne')]
    by_cases z : b = 0
    · simp [z]
    have p : 0 < (b:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
    have h := log_le_sub_one_of_pos (by positivity : 0 < ((b:ℝ)+1)/b)
    rw [log_div (by positivity) p.ne'] at h
    have g := mul_le_mul_of_nonneg_right h p.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ p.ne'] at g
    linarith

theorem logAllowed [NeZero Q] (l : b ≤ Q) :
    scale b - (b:ℝ)^2 ≤ log ((allowed b Q).card:ℝ) := by
  have p := Nat.factorial_pos b
  have low := log_le_log (show (0:ℝ) < ↑(b.factorial^b) by exact_mod_cast Nat.pow_pos p)
    (by exact_mod_cast many l : (↑(b.factorial^b):ℝ) ≤ (allowed b Q).card)
  rw [Nat.cast_pow,log_pow] at low
  unfold scale
  linarith only [low,mul_le_mul_of_nonneg_left (logFactorial b) (Nat.cast_nonneg b)]

theorem logWord [NeZero Q] (b : ℕ) :
    log (Fintype.card (Word b Q):ℝ) = ((b:ℝ)^2+1)*log Q := by
  simp [Word,Digits,Fintype.card_fun,ZMod.card,Fintype.card_option,
    Fintype.card_prod,log_pow,pow_two]
#print axioms logAllowed
#print axioms logWord
end BitScale.Interpolation

namespace BitScale.Interpolation
open Projected Real Finset
open scoped Classical
variable {b Q : ℕ}

theorem logBase (h : 4 ≤ b) (l : b ≤ Q) [NeZero Q] :
    scale b ≤ log (Fintype.card (Word b Q):ℝ) := by
  have logb := (levels b h).2.1
  rw [logWord]
  have g := log_le_log (show 0 < (b:ℝ) by exact_mod_cast (show 0 < b by omega))
    (show (b:ℝ) ≤ Q by exact_mod_cast l)
  unfold scale
  linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg (b:ℝ)),g,logb]

-- Explicit floor in the paper, with a factor four of slack.
theorem floorLoss (P q d : ℕ) (pd : 1 ≤ d) (pp : 32 ≤ P) (pq : 32 ≤ q) :
    let r : ℕ := (P^d * (q^d - 8^d)) / (8^d)^2
    (1 ≤ r) ∧ (d:ℝ)*(log P + log q) - (2*d*log 8 + log 4) ≤ log r := by
  let r : ℕ := (P^d * (q^d - 8^d)) / (8^d)^2
  have divp : 0 < (8^d)^2 := by positivity
  have gr (x : ℕ) (hx : 32 ≤ x) : 4*8^d ≤ x^d := by
    have t := Nat.pow_le_pow_left hx d
    rw [show 32=4*8 by decide,mul_pow] at t
    exact le_trans (Nat.mul_le_mul_right _ (show 4 ≤ 4^d from
      (by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) pd))) t
  have gp := gr P pp
  have gq := gr q pq
  have md := Nat.mod_add_div (P^d * (q^d - 8^d)) ((8^d)^2)
  have sm := Nat.mod_lt (P^d * (q^d - 8^d)) divp
  have u : P^d*q^d ≤ 4*(8^d)^2*r := by
    unfold r
    rw [Nat.mul_sub] at md sm; rw [Nat.mul_sub]
    have h₁ : 4*(P^d*8^d) ≤ P^d*q^d := by linarith only [Nat.mul_le_mul_left (P^d) gq]
    have h₂ : 16*(8^d)^2 ≤ P^d*q^d := by linarith only [Nat.mul_le_mul gp gq]
    rw [mul_assoc]
    omega
  have hp : 0 < P := by omega
  have hq : 0 < q := by omega
  have rp := lt_of_lt_of_le (show 0 < P^d*q^d by positivity) u
  have hr : 0 < r := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at rp;omega)
  refine ⟨hr,?_⟩
  have t := log_le_log
    (show (0:ℝ) < (P:ℝ)^d*q^d by positivity)
    (by exact_mod_cast u : (P:ℝ)^d*q^d ≤ 4*((8:ℝ)^d)^2*r)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow] at t
  norm_num at t
  change _ ≤ log (r:ℝ)
  linarith
end BitScale.Interpolation
