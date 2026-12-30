import MinorDFT
namespace BitScale.Minor
open Matrix Finset Real
noncomputable section

theorem binaryBound (m N : ℕ) (le : m ≤ N) (B : Matrix (Fin m) (Fin m) ℂ)
    (b : ∀ i j, ‖B i j‖ ≤ 1) : ‖B.det‖ ≤ (N:ℝ)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [det_succ_row_zero]
    apply (norm_sum_le _ _).trans
    have h (j : Fin (m+1)) :
        ‖(-1:ℂ)^j.val * B 0 j * (B.submatrix Fin.succ j.succAbove).det‖ ≤ (N:ℝ)^m := by
      rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (b _ _))
      exact ih (by omega) _ (fun i k => b _ _)
    apply (sum_le_sum (s:=univ) (fun j _ => h j)).trans
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,pow_succ,mul_comm ((N:ℝ)^m)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
theorem extract (A : Matrix I J ℂ) (ab : ∀ i j, ‖A i j‖ ≤ 1)
    (k : ℕ) (E : ℝ) (ep : 0 < E) (many : 1 ≤ Fintype.card I)
    (level : (k:ℝ) * log (Fintype.card I:ℝ) ≤ E)
    (big : ((Fintype.card I:ℝ) + Fintype.card J)*log 2 + 2*E < logvol A) :
    ∃ s : Finset I, ∃ t : Finset J, s.card=t.card ∧ k ≤ s.card ∧ exp E ≤ ‖minor A s t‖ := by
  have ex : ∃ s t, exp E < ‖minor A s t‖ := by
    by_contra! small
    have a (s : Finset I) : (∑ t, ‖minor A s t‖^2) ≤
        (2:ℝ)^(Fintype.card J) * exp E ^ 2 := by
      have h := sum_le_sum (s:=univ) (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (small s t) 2)
      simpa [Fintype.card_finset] using h
    have h : vol A ≤ (2:ℝ)^(Fintype.card I) * ((2:ℝ)^(Fintype.card J) * exp E ^ 2) := by
      rw [gramExpansion]
      simpa [Fintype.card_finset] using sum_le_sum (s:=univ) (fun s _ => a s)
    have u := log_le_log (zero_lt_one.trans_le (atLeastOne A)) h
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,
      log_pow,log_pow,log_exp] at u
    unfold logvol at big
    norm_num at u
    linarith
  obtain ⟨s,t,h⟩ := ex
  have eq : s.card = t.card := by
    by_contra e
    simp [minor,e] at h
    exact (not_lt.mpr (exp_pos E).le) h
  refine ⟨s,t,eq,?_,h.le⟩
  rw [minor,dite_eq_left eq] at h
  have sz := eq.ge.trans (card_le_univ s)
  have b := binaryBound t.card (Fintype.card I) sz
    (A.submatrix (enum s eq) (enum t rfl)) (fun _ _ => ab _ _)
  have a := log_lt_log (exp_pos E) (h.trans_le b)
  rw [log_pow,log_exp] at a
  by_contra! e
  have r : (t.card:ℝ) ≤ k := by exact_mod_cast (eq.ge.trans e.le)
  linarith only [a,level,mul_le_mul_of_nonneg_right r (log_nonneg (by exact_mod_cast many : (1:ℝ) ≤ Fintype.card I))]

variable {q : ℕ}
def Good (z : Fin q → ℂ) := univ.filter fun j => ‖1 + star (z j)‖ ≤ 1

theorem pickPerm {Ω : Type} [Fintype Ω] (pr : Ω → ℝ) (π : Ω → Equiv.Perm (Fin q))
    (pos : ∀ w, 0 ≤ pr w) (mass : ∑ w, pr w = 1) (hq : 0 < q)
    (z : Fin q → ℂ) (hz : ∀ i, z i ^ q = 1) (hu : ∀ i, ‖z i‖ = 1) (inj : Function.Injective z)
    (k : ℕ) (g : ℝ)
    (avg : ∀ j ∈ Good z, g ≤ ∑ w, pr w * log (Z k (phase (π w) (z j)))) :
    ∃ w, ((Good z).card:ℝ)*g ≤ logvol (L q * A (π w)) := by
  have ex : (univ : Finset Ω).Nonempty := by
    by_contra no
    simp [not_nonempty_iff_eq_empty.mp no] at mass
  obtain ⟨w,_,hi⟩ := exists_max_image univ (fun w => logvol (L q * A (π w))) ex
  refine ⟨w,?_⟩
  have a := sum_le_sum (s:=Good z) avg
  rw [sum_const,nsmul_eq_mul,sum_comm] at a
  apply a.trans
  calc
    _ ≤ ∑ x, pr x * logvol (L q * A (π w)) := by
      apply sum_le_sum
      intro x hx
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (pos x)
      apply le_trans _ (hi x hx)
      rw [frequency _ z hq hz hu inj]
      apply (sum_le_sum (s:=Good z) (fun j _ => phaseLe (phase (π x) (z j)) k)).trans
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => log_nonneg (atLeastOne _))
    _ = _ := by rw [←sum_mul,mass,one_mul]

#print axioms extract
#print axioms pickPerm
end
end BitScale.Minor
