import MinorVolume
import StripTransfer

namespace BitScale.Minor
open Real Matrix Finset
noncomputable section
variable {q : ℕ}

def E (a : ℝ) (q : ℕ) := a * (q:ℝ)^2 * log q / 32
def order (a : ℝ) (q : ℕ) := ⌈a * (q:ℝ)^2 / 256⌉₊

theorem estimates {q a g M : ℝ} (hq : 4 ≤ q) (ap : 0 < a)
    (hl : 512 ≤ a*log q) (gm : a*q*log q ≤ g) (size : 1 ≤ M) (bound : M ≤ 4*q^2) :
    (0 < a*q^2*log q/32) ∧
    ((⌈a*q^2/256⌉₊ : ℕ):ℝ) * log M ≤ a*q^2*log q/32 ∧
    (M+q^2)*log 2 + 2*(a*q^2*log q/32) + M*log 3 + q^2*log 3 + q*log (1+M) < q*g/8 := by
  have qp : 0 < q := by linarith
  have lg := log_pos (show 1 < q by linarith)
  have sq : q ≤ q^2 := by nlinarith
  have r : 1+M ≤ q^4 := by nlinarith [show 16 ≤ q^2 by nlinarith]
  have l := log_le_log (show 0 < 1+M by linarith) r
  rw [log_pow] at l
  norm_num at l
  have lm := log_le_log (show 0 < M by linarith) (show M ≤ 1+M by linarith)
  have lq := log_le_sub_one_of_pos qp
  have bs : 512 ≤ a*q^2 := by
    linarith only [hl,mul_le_mul_of_nonneg_left (show log q ≤ q^2 by linarith) ap.le]
  have ord := Nat.ceil_lt_add_one (show 0 ≤ a*q^2/256 by positivity)
  have up : (⌈a*q^2/256⌉₊:ℝ) ≤ a*q^2/128 := by linarith
  refine ⟨by positivity,?_,?_⟩
  · have mp : 0 ≤ log M := log_nonneg size
    linarith only [mul_le_mul_of_nonneg_right up mp,
      mul_le_mul_of_nonneg_left (lm.trans l) (show 0 ≤ a*q^2 by positivity)]
  · have b2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have b3 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    linarith only [mul_le_mul_of_nonneg_left gm qp.le,
      mul_le_mul_of_nonneg_left hl (sq_nonneg q),
      mul_le_mul_of_nonneg_left b2 (show 0 ≤ M+q^2 by linarith),
      mul_le_mul_of_nonneg_left b3 (show 0 ≤ M by linarith),
      mul_le_mul_of_nonneg_left b3 (sq_nonneg q),
      mul_le_mul_of_nonneg_left l qp.le,mul_le_mul_of_nonneg_left lq qp.le,
      bound,qp,sq_nonneg q]

theorem magnitudes {a : ℝ} (hq : 4 ≤ q) (ap : 0 < a)
    (n : ℕ) (ns : 1 ≤ n) (nb : n ≤ 10*q^2) :
    a/2560 * n ≤ (order a q:ℝ) ∧ a/2560 * n * log n ≤ E a q := by
  have z : (4:ℝ) ≤ q := by exact_mod_cast hq
  have qp : (0:ℝ) < q := by linarith
  have s : (1:ℝ) ≤ n := by exact_mod_cast ns
  have t : (n:ℝ) ≤ 10*(q:ℝ)^2 := by exact_mod_cast nb
  constructor
  · apply le_trans _ (Nat.le_ceil _)
    linarith only [mul_le_mul_of_nonneg_left t ap.le]
  · have h : (n:ℝ) ≤ (q:ℝ)^4 := by nlinarith [show 16 ≤ (q:ℝ)^2 by nlinarith]
    have l := log_le_log (show (0:ℝ) < n by linarith) h
    rw [log_pow] at l
    norm_num at l
    have p := log_nonneg s
    have g := log_pos (show (1:ℝ) < q by linarith)
    unfold E
    linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ a * log n by positivity),
      mul_le_mul_of_nonneg_left l (show 0 ≤ a*(q:ℝ)^2 by positivity),
      show 0 < a*(q:ℝ)^2*log q by positivity]

def Large (B : Matrix (Grid q) (Square q) ℂ) (a : ℝ) :=
  ∃ s : Finset (Grid q), ∃ t : Finset (Square q), s.card = t.card ∧ order a q ≤ s.card ∧
    exp (E a q) ≤ ‖minor B s t‖

theorem largeBoth (π : Equiv.Perm (Fin q)) {a g : ℝ}
    (hq : 4 ≤ q) (ap : 0 < a) (hl : 512 ≤ a*log q) (gm : a*q*log q ≤ g)
    (pick : (q:ℝ)*g/8 ≤ logvol (L q * A π)) :
    Large (R π) a ∧ Large (A π) a := by
  let M := (Fintype.card (Grid q):ℝ)
  have qr : (4:ℝ) ≤ q := by exact_mod_cast hq
  have size : 1 ≤ M := by simp [M,Grid];nlinarith
  have bound : M ≤ 4*(q:ℝ)^2 := by simp [M,Grid];nlinarith
  obtain ⟨p,o,upper⟩ := estimates qr ap hl gm size bound
  have S : (Fintype.card (Square q):ℝ) = (q:ℝ)^2 := by simp [Square,pow_two]
  have mc : 1 ≤ Fintype.card (Grid q) := by unfold M at size; exact_mod_cast size
  have d := logMul (L q) (A π)
  have f := foldBound q
  have b := recoverVolume π
  have more : 0 ≤ log (1+M) := log_nonneg (by linarith)
  have l3 : 0 ≤ log 3 := log_nonneg (by norm_num)
  constructor
  · apply extract (R π) (normR π) _ _ p mc o
    rw [S]
    unfold M at *
    linarith only [pick,d,f,b,upper]
  · apply extract (A π) (normA π) _ _ p mc o
    rw [S]
    unfold M at *
    linarith only [pick,d,f,upper,mul_nonneg (sq_nonneg (q:ℝ)) l3,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) more]

theorem simultaneous {Ω : Type} [Fintype Ω] (pr : Ω → ℝ) (π : Ω → Equiv.Perm (Fin q))
    (pos : ∀ w, 0 ≤ pr w) (mass : ∑ w, pr w = 1)
    (z : Fin q → ℂ) (hz : ∀ i, z i ^ q = 1) (hu : ∀ i, ‖z i‖ = 1) (inj : Function.Injective z)
    (good : q ≤ 8*(Good z).card)
    (k : ℕ) (a g : ℝ) (hq : 4 ≤ q) (ap : 0 < a)
    (hl : 512 ≤ a*log q) (gm : a*q*log q ≤ g)
    (avg : ∀ j ∈ Good z, g ≤ ∑ w, pr w * log (Z k (phase (π w) (z j)))) :
    ∃ w, Strip.rowMinor (π w) (order a q) (exp (E a q)) ∧ Large (A (π w)) a := by
  obtain ⟨w,win⟩ := pickPerm pr π pos mass (by omega) z hz hu inj k g avg
  have qp : (4:ℝ) ≤ q := by exact_mod_cast hq
  have h : (q:ℝ) ≤ 8*((Good z).card:ℝ) := by exact_mod_cast good
  have lg := log_pos (show (1:ℝ) < q by linarith)
  have gp : 0 ≤ g := le_trans (by positivity) gm
  have pick : (q:ℝ)*g/8 ≤ logvol (L q * A (π w)) := by
    linarith only [win,mul_le_mul_of_nonneg_right h gp]
  obtain ⟨r,s⟩ := largeBoth (π w) hq ap hl gm pick
  exact ⟨w,Strip.transferMinor (π w) (exp_pos _) r,s⟩
#print axioms simultaneous
#print axioms magnitudes
end
end BitScale.Minor
