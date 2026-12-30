import BlockTriParent

namespace BitScale.Minor
open Matrix Finset Real
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def align (e : I ≃ J) (s : Finset I) {k l : ℕ}
    (h : s.card = k) (g : (e.finsetCongr s).card = l) : Fin k ≃ Fin l :=
  let a := Fintype.equivFinOfCardEq (show Fintype.card ↥s = k by simp [h])
  let b := Fintype.equivFinOfCardEq (show Fintype.card ↥(e.finsetCongr s) = l by rw [Fintype.card_coe,g])
  let u : ↥s ≃ ↥(e.finsetCongr s) := Equiv.subtypeEquiv e (by
    intro x
    rw [Equiv.finsetCongr_apply,mem_map_equiv,e.symm_apply_apply])
  a.symm.trans (u.trans b)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem align_eq (e : I ≃ J) (s : Finset I) {k l : ℕ}
    (h : s.card = k) (g : (e.finsetCongr s).card = l) :
    enum (e.finsetCongr s) g ∘ align e s h g = e ∘ enum s h := by
  funext x
  simp [align,enum]
  rfl

theorem normMinorEquiv (A : Matrix J J ℂ) (e f : I ≃ J) (s t : Finset I) :
    ‖minor (A.submatrix e f) s t‖ = ‖minor A (e.finsetCongr s) (f.finsetCongr t)‖ := by
  by_cases h : s.card = t.card
  · have g : (e.finsetCongr s).card = (f.finsetCongr t).card := by
      simp [Equiv.finsetCongr_apply,h]
    rw [minor,minor,dite_eq_left h,dite_eq_left g]
    rw [←norm_reindex (align e s h g).symm (align f t rfl rfl).symm,
      Equiv.symm_symm,Equiv.symm_symm,submatrix_submatrix,submatrix_submatrix,align_eq,align_eq]
  · have g : (e.finsetCongr s).card ≠ (f.finsetCongr t).card := by
      simp [Equiv.finsetCongr_apply,h]
    rw [minor,minor,dite_eq_right h,dite_eq_right g]

theorem ZEquiv (A : Matrix J J ℂ) (e f : I ≃ J) (k : ℕ) :
    Z k (A.submatrix e f) = Z k A := by
  unfold Z
  conv_rhs => rw [← Equiv.sum_comp e.finsetCongr]
  apply sum_congr rfl
  intro s _
  conv_rhs => rw [← Equiv.sum_comp f.finsetCongr]
  apply sum_congr rfl
  intro t _
  have card : (f.finsetCongr t).card = t.card := by simp [Equiv.finsetCongr_apply]
  rw [normMinorEquiv,card]

theorem rowBodyZ {b p : ℕ} (perm : Children b p) (ord : Order b p) (z : ℂ) (k : ℕ) :
    Z k (rowBody perm ord z) = Z k (phase (parent perm ord) z) := ZEquiv _ _ _ _

#print axioms rowBodyZ
end
end BitScale.Minor
