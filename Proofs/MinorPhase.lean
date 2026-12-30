import Phase
import MinorBounds

namespace BitScale.Minor
open Real Matrix Finset
noncomputable section

def PhaseEstimate (P b : ℕ) (δ : ℝ) :=
  ∀ h : ℕ, ∃ (Ω : Type) (_ : Fintype Ω) (pr : Ω → ℝ) (perm : Ω → Equiv.Perm (Fin (P*b^h))),
    (∀ w, 0 ≤ pr w) ∧ (∑ w, pr w = 1) ∧
    ∀ z : ℂ, ‖z‖=1 → ‖1 + star z‖ ≤ 1 →
      δ * h * (b:ℝ)^h * log b ≤ ∑ w, pr w * log (Z (b^h) (phase (perm w) z))

theorem chooseHeight (P b : ℕ) (δ : ℝ) (hP : 0 < P) (hb : 1 < b) (hδ : 0 < δ) (N : ℕ) :
    let a := δ / (2*P)
    ∃ h : ℕ, N ≤ P*b^h ∧ 4 ≤ P*b^h ∧
      512 ≤ a*log ((P*b^h:ℕ):ℝ) ∧ a*(P*b^h:ℕ)*log ((P*b^h:ℕ):ℝ) ≤ δ*h*(b:ℝ)^h*log b := by
  have hr : (1:ℝ)<b := by exact_mod_cast hb
  have p : (0:ℝ)<P := by exact_mod_cast hP
  have r := log_pos hr
  let a := δ / (2*P)
  have ap : 0<a := by unfold a; positivity
  have np := log_natCast_nonneg P
  obtain ⟨u,hu⟩ := exists_nat_ge ((512/a + log P)/log b)
  let h := u+N+4
  have le : (u:ℝ) ≤ h := by exact_mod_cast (show u ≤ h by unfold h; omega)
  have g := (div_le_iff₀ r).mp (hu.trans le)
  have bound : h ≤ P*b^h := (Nat.lt_pow_self hb).le.trans (Nat.le_mul_of_pos_left _ hP)
  refine ⟨h,by unfold h at *; omega,by unfold h at *; omega,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_pow,log_mul p.ne' (by positivity),log_pow]
    apply (div_le_iff₀' ap).mp
    linarith
  · rw [Nat.cast_mul,Nat.cast_pow,log_mul p.ne' (by positivity),log_pow]
    have l : log P + (h:ℝ)*log b ≤ 2*((h:ℝ)*log b) := by
      linarith [show 0 < 512/a by positivity]
    apply le_trans (mul_le_mul_of_nonneg_left l
      (by positivity : 0 ≤ δ/(2*P)*((P:ℝ)*b^h)))
    apply le_of_eq
    field_simp

theorem phaseToStrips (P b : ℕ) (δ : ℝ) (hP : 0 < P) (hb : 1 < b) (hδ : 0 < δ)
    (phaseAvg : PhaseEstimate P b δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ 4 ≤ q ∧
      ∃ perm : Equiv.Perm (Fin q), Strip.rowMinor perm (order a q) (exp (E a q)) ∧ Large (A perm) a := by
  refine ⟨δ/(2*P),by positivity,fun N => ?_⟩
  obtain ⟨h,n,sz,hl,gm⟩ := chooseHeight P b δ hP hb hδ N
  obtain ⟨z,hz,hu,inj,good⟩ := rootsMany _ sz
  obtain ⟨Ω,inst,pr,perm,pos,mass,avg⟩ := phaseAvg h
  obtain ⟨w,win⟩ := simultaneous pr perm pos mass z hz hu inj good (b^h) (δ/(2*P))
    _ sz (by positivity) hl gm (fun j hj => avg (z j) (hu j) (mem_filter.mp hj).2)
  exact ⟨_,n,sz,perm w,win⟩
#print axioms phaseToStrips
end
end BitScale.Minor
