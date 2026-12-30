import RecursionStep
namespace BitScale.Recursion
open Finset Real Matrix Minor
noncomputable section
variable {b p k P : ℕ}

/-- The child samples need not be independent. We use a single permutation
in all child blocks, then resample shifts and masks independently.
This choice works simultaneously for all the requested values of z. -/
theorem iterate (big : 10000000 ≤ log (b:ℝ)) (bb : (10:ℝ)^24 ≤ b)
    (pc : 256000*b ≤ P) (hp : 0 < P)
    (step : ∀ k p, 0 < k → p=P*k → ∀ perm d, Round b p k perm d) (h : ℕ) :
    ∃ E : Expect (Equiv.Perm (Fin (P*b^h))), Law E ∧
      ∀ z : ℂ, ‖z‖=1 → ‖1+star z‖ ≤ 1 →
      (1/32000:ℝ)*h*(b:ℝ)^h*log b ≤ E (score (b^h) z) := by
  classical
  have bp : 0 < b := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ)<10^24) bb)
  induction h with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,mul_zero,zero_mul]
    refine ⟨fun f => f (Equiv.refl _),point _,fun z unit small => ?_⟩
    exact log_nonneg (phaseMass _ (by simpa using (show 1 ≤ P from hp) : 1 ≤ P*b^0) unit small)
  | succ h ih =>
    obtain ⟨E,law,bound⟩ := ih
    have le : b^h ≤ P*b^h := Nat.le_mul_of_pos_left _ hp
    choose A laws good using fun perm : Equiv.Perm (Fin (P*b^h)) =>
      grow perm le big bb pc rfl (step _ _ (pow_pos bp _) rfl perm)
    rw [pow_succ, show P*(b^h*b) = b*(P*b^h) by ring]
    refine ⟨_,bind law laws,fun z unit small => ?_⟩
    have ge := mono law (fun x => good x z unit small)
    rw [affine law] at ge
    have bh := mul_le_mul_of_nonneg_left (bound z unit small) (by positivity : 0 ≤ (b:ℝ))
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,pow_succ] at ge bh ⊢
    apply le_trans _ ge
    linarith only [bh]

theorem phaseEstimate (big : 10000000 ≤ log (b:ℝ)) (bb : (10:ℝ)^24 ≤ b)
    (pc : 256000*b ≤ P) (hp : 0 < P)
    (step : ∀ k p, 0 < k → p=P*k → ∀ perm d, Round b p k perm d) :
    PhaseEstimate P b (1/32000) := by
  intro h
  obtain ⟨E,⟨Ω,inst,r,x,pr,hu,formula⟩,low⟩ := iterate big bb pc hp step h
  exact ⟨Ω,inst,r,x,pr,hu,fun z hz small => (low z hz small).trans_eq (formula _)⟩

theorem scales : ∃ b P : ℕ, 1 < b ∧ 0 < P ∧ 256000*b ≤ P ∧
    10000000 ≤ log (b:ℝ) ∧ (10:ℝ)^24 ≤ b := by
  obtain ⟨b,le⟩ := exists_nat_ge (max (exp 10000000) ((10:ℝ)^24))
  obtain ⟨ex,bb⟩ := max_le_iff.mp le
  have h : 1 < b := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (1:ℝ)<10^24) bb)
  have g := log_le_log (exp_pos _) ex
  rw [log_exp] at g
  exact ⟨b,256000*b,h,by omega,le_rfl,g,bb⟩

#print axioms phaseEstimate
end
end BitScale.Recursion
