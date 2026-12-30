import RotationPattern
import OrderFList

namespace BitScale.Rotation
open Minor Finset OrderF Matrix
noncomputable section
variable {b p : ℕ} {G : Type} [LinearOrder G]

abbrev Mat (b p : ℕ) := Matrix (Blocks b p) (Blocks b p) ℂ

theorem orderedRotates (perm : Children b p) (g : Blocks b p → G) (k : G)
    (z α : ℂ) (unit : α*z=1) (n : ℕ) (flags : Bits → G → Bits)
    (flag : ∀ v, flags v k = cutoff n v)
    (Y : Bits → Mat b p) (f : (Blocks b p → ℂ) →ₗ[ℂ] ℂ)
    (new : ∀ v i, i ∈ groupList g (rank perm) (rank_inj perm) k →
      Y v i = rowBody perm (OrderF.moved g (rank perm) (rank_inj perm) (flags v)) z i) :
    Rotates α n (groupList g (rank perm) (rank_inj perm) k)
      (fun i => f (rowBody perm (base g (rank perm) (rank_inj perm)) z i))
      (fun v i => f (Y v i)) := by
  intro i l t e v
  obtain ⟨u,u',w,w',h,h',earlier,sorted⟩ := rankLists perm g (flags v) k
  rw [e] at h h' sorted
  rw [flag v] at h'
  have same (o : Order b p) (a : Blocks b p) : (parent perm o (o a)).val = rank perm a :=
    congrArg Fin.val (parentAt perm o a.1 a.2)
  have mem : i ∈ groupList g (rank perm) (rank_inj perm) k := by rw [e]; simp
  dsimp only
  rw [new v i mem]
  exact stableLinear _ _ _ _ col _ (same _) (same _) z α unit i l t _ u u' w w'
    h h' earlier sorted f

theorem sameWeights {l : List (Blocks b p)}
    {A B : Mat b p} (wt : Blocks b p → ℝ) (prev : Blocks b p → Option (Blocks b p))
    (pred : ∀ a j k, l = j++a::k → prev a = j.getLast?)
    (nn : ∀ i ∈ l, 0 ≤ wt i)
    (old : ∀ i ∈ l, A i = weighted B wt prev i)
    (f : (Blocks b p → ℂ) →ₗ[ℂ] ℂ) :
    Differs l (fun i => f (B i)) (fun i => f (A i)) wt := by
  intro i j k e
  have mem : i ∈ l := by rw [e];simp
  dsimp only
  rw [old i mem]
  exact matrixDiff B wt prev f l pred nn i j k e

theorem rowPattern (perm : Children b p) (g : Blocks b p → G) (k : G)
    (z : ℂ) (unit : ‖z‖=1) (phaseBound : ‖1 + star z‖ ≤ 1)
    (big : 10000000 ≤ Real.log (b:ℝ))
    (l t : List (Blocks b p)) (size : (l++t).length ≤ b)
    (split : groupList g (rank perm) (rank_inj perm) k = l++t)
    (flags : Bits → G → Bits) (flag : ∀ v, flags v k = cutoff l.length v)
    (wt : Blocks b p → ℝ) (prev : Blocks b p → Option (Blocks b p))
    (pred : ∀ a j k, l++t = j++a::k → prev a = j.getLast?)
    (mode : (l = [] ∧ ∀ i ∈ t, wt i = 1/4) ∨
       ((b:ℝ) ≤ 32000000*t.length ∧
       (∀ i ∈ l, wt i = Real.exp (Real.log b/4000)) ∧ (∀ i ∈ t, wt i = ((b:ℝ)^3)⁻¹)))
    (A : Mat b p) (Y : Bits → Mat b p)
    (old : ∀ i ∈ l++t,
      A i = weighted (rowBody perm (base g (rank perm) (rank_inj perm)) z) wt prev i)
    (new : ∀ v i, i ∈ l++t →
      Y v i = rowBody perm (OrderF.moved g (rank perm) (rank_inj perm) (flags v)) z i)
    (f : (Blocks b p → ℂ) →ₗ[ℂ] ℂ) :
    Occ.Pattern l.length 1 b (∑ i ∈ (l++t).toFinset, ‖f (A i)‖^2)
       (fun v => ∑ i ∈ (l++t).toFinset, ‖f (Y v i)‖^2) ∧
    ∀ v, (∑ i ∈ (l++t).toFinset, ‖f (A i)‖^2) ≤ (b:ℝ)^4*∑ i ∈ (l++t).toFinset, ‖f (Y v i)‖^2 := by
  have bp : (0:ℝ) < b := by
    by_cases e : b=0
    · norm_num [e] at big
    · positivity
  have αz : star z * z = 1 := by
    rw [mul_comm]
    change z * (starRingEnd ℂ) z = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit];simp
  have αn : Complex.normSq (star z) = 1 := by
    rw [Complex.normSq_eq_norm_sq,norm_star,unit,one_pow]
  have scale : Complex.normSq ((1+star z)/2) ≤ 1/4 := by
    rw [Complex.normSq_div,Complex.normSq_eq_norm_sq]
    have h := pow_le_pow_left₀ (norm_nonneg _) phaseBound 2
    change ‖1+star z‖^2 / Complex.normSq (2:ℂ) ≤ 1/4
    rw [show Complex.normSq (2:ℂ) = 4 by norm_num [Complex.normSq_apply]]
    linarith only [h]
  have nn (i) (hi : i ∈ l++t) : 0 ≤ wt i := by
    rcases mode with ⟨rfl,q⟩|⟨_,p,q⟩
    · rw [q i hi];norm_num
    · rcases List.mem_append.mp hi with h|h
      · rw [p i h];positivity
      · rw [q i h];positivity
  have dif := sameWeights wt prev pred nn old f
  have rot := orderedRotates perm g k z _ αz _ flags flag Y f (by rw [split];exact new)
  rw [split] at rot
  have nd : (l++t).Nodup := by
    rw [←split]; exact (contents_nodup _).filter _
  rcases mode with ⟨rfl,q⟩|⟨len,pay1,pay2⟩
  · apply smallPattern _ _ _ _ _ nd dif _ _ (by linarith [Real.log_le_sub_one_of_pos bp]) q
    intro v i m
    obtain ⟨j,r,eq⟩ := List.append_of_mem m
    have e := rot i j r eq v
    simp [cutoff,runZero _ _ _ (show ∀ i, cutoff 0 v i = false by intro i;simp [cutoff])] at e
    exact e
  · exact largePattern _ αn scale _ _ _ _ _ _ nd dif rot _ big (by exact_mod_cast size)
      len pay1 pay2
#print axioms orderedRotates
#print axioms rowPattern
end
end BitScale.Rotation
