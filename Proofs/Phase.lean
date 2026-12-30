import AnalysisBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace BitScale.Minor
open Real Finset
noncomputable section

def argument (q : ℕ) (i : Fin q) : ℝ := (i.val:ℝ) * (2 * π) / q
def rootPhase (q : ℕ) (i : Fin q) : ℂ := Complex.exp ((argument q i:ℂ) * Complex.I)

theorem argInterval (q : ℕ) (i : Fin q) : 0 ≤ argument q i ∧ argument q i < 2 * π := by
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q from i.pos)
  have h : (i.val:ℝ) < q := by exact_mod_cast i.isLt
  unfold argument
  exact ⟨by positivity,(div_lt_iff₀ hq).mpr (by linarith only [mul_lt_mul_of_pos_right h two_pi_pos])⟩

theorem rootExact (q : ℕ) (i : Fin q) : (rootPhase q i)^q = 1 := by
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 from i.pos.ne')
  unfold rootPhase argument
  rw [← Complex.exp_natCast_mul]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  rw [show (q:ℂ) * ((i.val * (2 * (π:ℂ)) / q) * Complex.I) =
    (i.val:ℂ) * (2 * π * Complex.I) by field_simp]
  rw [Complex.exp_natCast_mul,Complex.exp_two_pi_mul_I,one_pow]

theorem rootNorm (q : ℕ) (i : Fin q) : ‖rootPhase q i‖ = 1 := by
  simp [rootPhase,Complex.norm_exp]

theorem rootInject (q : ℕ) : Function.Injective (rootPhase q) := by
  intro i j e
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from i.pos)
  have a := argInterval q i
  have b := argInterval q j
  have h : Complex.exp (((argument q i - argument q j : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul,Complex.exp_sub]
    exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr e
  have c := congrArg Complex.re h
  rw [Complex.exp_ofReal_mul_I_re,Complex.one_re] at c
  have z : argument q i - argument q j = 0 :=
    (cos_eq_one_iff_of_lt_of_lt (by linarith : -(2*π) < argument q i - argument q j)
      (by linarith)).mp c
  have eq := (div_left_inj₀ hq.ne').mp (sub_eq_zero.mp z :
    (i.val:ℝ)*(2*π)/q = (j.val:ℝ)*(2*π)/q)
  exact Fin.ext (by exact_mod_cast mul_right_cancel₀ two_pi_pos.ne' eq)

theorem middleArc (x : ℝ) (xl : 2*π / 3 ≤ x) (xu : x ≤ 4*π / 3) :
    Real.cos x ≤ -(1/2) := by
  have c : Real.cos (2*π / 3) = -(1/2) := by
    rw [show 2*π / 3 = π - π / 3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  have pos : 0 ≤ 2*π/3 := by positivity
  rw [← c]
  rcases le_total x π with h|h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi pos h xl
  · rw [← Real.cos_two_pi_sub x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi pos (by linarith) (by linarith)

theorem phaseSmall (q : ℕ) (i : Fin q) (lo : q ≤ 3*i.val) (hi : 3*i.val ≤ 2*q) :
    ‖1 + star (rootPhase q i)‖ ≤ 1 := by
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q from i.pos)
  have l : (q:ℝ) ≤ 3*i.val := by exact_mod_cast lo
  have u : 3*(i.val:ℝ) ≤ 2*q := by exact_mod_cast hi
  have a : 2*π/3 ≤ argument q i := by
    apply (le_div_iff₀ hq).mpr
    linarith only [mul_le_mul_of_nonneg_right l Real.pi_pos.le]
  have b : argument q i ≤ 4*π/3 := by
    apply (div_le_iff₀ hq).mpr
    linarith only [mul_le_mul_of_nonneg_right u Real.pi_pos.le]
  have re : (rootPhase q i).re ≤ -(1/2) := by
    unfold rootPhase
    rw [Complex.exp_ofReal_mul_I_re]
    exact middleArc _ a b
  apply le_of_sq_le_sq _ zero_le_one
  rw [Complex.sq_norm,Complex.normSq_add,Complex.star_def,Complex.normSq_conj,
      Complex.normSq_eq_norm_sq (rootPhase q i),rootNorm]
  simp
  linarith

theorem rootsSharp (q : ℕ) (hq : 4 ≤ q) :
    q ≤ 3 * (univ.filter fun i => ‖1 + star (rootPhase q i)‖ ≤ 1).card + 3 := by
  let m := 2*q/3 + 1 - (q+2)/3
  let f := fun j : Fin m => (⟨(q+2)/3+j.val,by unfold m at j; omega⟩ : Fin q)
  let S := univ.filter fun i => ‖1 + star (rootPhase q i)‖ ≤ 1
  have sub (j : Fin m) : f j ∈ S := by
    have h := j.isLt
    unfold m at h
    apply mem_filter.mpr
    exact ⟨mem_univ _,phaseSmall _ _ (by unfold f; dsimp;omega) (by unfold f;dsimp;omega)⟩
  have inj : Function.Injective f := by
    intro x y e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  have bound := Fintype.card_le_of_injective (fun j => (⟨f j,sub j⟩ : ↥S))
    (fun x y g => inj (congrArg Subtype.val g))
  rw [Fintype.card_fin,Fintype.card_coe] at bound
  unfold m S at bound
  omega

theorem rootsMany (q : ℕ) (hq : 4 ≤ q) : ∃ z : Fin q → ℂ, (∀ i, z i ^ q = 1) ∧
    (∀ i, ‖z i‖ = 1) ∧ Function.Injective z ∧
    q ≤ 8*(Finset.univ.filter fun i => ‖1 + star (z i)‖ ≤ 1).card :=
  ⟨rootPhase q,rootExact q,rootNorm q,rootInject q,by have := rootsSharp q hq;omega⟩
#print axioms rootsMany
end
end BitScale.Minor
