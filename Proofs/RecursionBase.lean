import BlockTriMinor
import MinorPhase
namespace BitScale.Recursion
open Finset Matrix Minor Real
noncomputable section
variable {p k : ℕ} {z : ℂ}

theorem lowerDet (A : Matrix (Fin k) (Fin k) ℂ) (h : ∀ i j, i < j → A i j = 0) :
    A.det = ∏ i, A i i := by
  rw [Matrix.det_apply',sum_eq_single (Equiv.refl _)]
  · simp
  · intro σ _ ne
    have ex : ∃ i, σ i < i := by
      by_contra! no
      apply ne
      apply Equiv.ext
      intro i
      change σ i = i
      by_contra bad
      have less := sum_lt_sum (s:=univ) (f:=fun y => y.val) (g:=fun y => (σ y).val)
        (fun y _ => no y) ⟨i,mem_univ _,lt_of_le_of_ne (no i) (fun e => bad (Fin.ext e.symm))⟩
      exact (ne_of_lt less) (Equiv.sum_comp σ (fun y => y.val)).symm
    obtain ⟨i,hi⟩ := ex
    rw [prod_eq_zero (f:=fun j => A (σ j) j) (mem_univ i) (h _ _ hi),mul_zero]
  · simp

theorem indexMinor (A : Matrix (Fin p) (Fin p) ℂ) (r c : Fin k → Fin p)
    (ir : Function.Injective r) (ic : Function.Injective c) :
    ‖minor A (univ.image r) (univ.image c)‖ = ‖(A.submatrix r c).det‖ := by
  have eq : (univ.image r).card = (univ.image c).card := by
    simp [card_image_of_injective _ ir,card_image_of_injective _ ic]
  let e (u : Fin k → Fin p) (inj : Function.Injective u) (h : (univ.image u).card = (univ.image c).card) :=
    (Equiv.ofBijective (fun i : Fin k =>
      (Fintype.equivFinOfCardEq (show Fintype.card ↥(univ.image u) = (univ.image c).card by rw [Fintype.card_coe]; exact h))
        ⟨u i,mem_image_of_mem u (mem_univ i)⟩) (by
          apply (Fintype.bijective_iff_injective_and_card _).mpr
          constructor
          · intro x y g
            exact inj (congrArg Subtype.val
              ((Fintype.equivFinOfCardEq
                (show Fintype.card ↥(univ.image u) = (univ.image c).card by rw [Fintype.card_coe]; exact h)).injective g))
          · simp [card_image_of_injective _ ic]))
  have aux (u : Fin k → Fin p) (inj : Function.Injective u) (h : (univ.image u).card = (univ.image c).card) :
      enum (univ.image u) h ∘ e u inj h = u := by
    funext i
    let f := Fintype.equivFinOfCardEq (show Fintype.card ↥(univ.image u) = (univ.image c).card by rw [Fintype.card_coe]; exact h)
    exact congrArg Subtype.val (f.symm_apply_apply ⟨u i,mem_image_of_mem u (mem_univ i)⟩)
  rw [minor,dite_eq_left eq,←norm_reindex (e r ir eq).symm (e c ic rfl).symm,
    Equiv.symm_symm,Equiv.symm_symm,submatrix_submatrix,aux r ir eq,aux c ic rfl]

theorem phaseEntry (perm : Equiv.Perm (Fin p)) (z : ℂ) (i j : Fin p) :
    phase perm z i j =
      if perm i < j then 0 else z^(F perm i.val j.val)*(1-z) := by
  let s := fun t => (univ : Finset (Fin p)).filter fun a => a.val < t ∧ (perm a).val < j.val
  change z^(s (i.val+1)).card - z*z^(s i.val).card =
      if perm i < j then 0 else z^(s i.val).card*(1-z)
  split
  · rename_i h
    have ins : s (i.val+1) = insert i (s i.val) := by
      ext a
      simp only [s,mem_filter,mem_univ,true_and,mem_insert]
      by_cases e : a = i
      · subst a; exact iff_of_true ⟨by omega,h⟩ (.inl rfl)
      · have ne : a.val ≠ i.val := fun g => e (Fin.ext g)
        omega
    have out : i ∉ s i.val := by simp [s]
    rw [ins,card_insert_of_notMem out,pow_succ];ring
  · rename_i h
    have e : s (i.val+1) = s i.val := by
      ext a
      simp only [s,mem_filter,mem_univ,true_and]
      by_cases g : a = i
      · subst a; omega
      · have ne : a.val ≠ i.val := fun k => g (Fin.ext k)
        omega
    rw [e];ring

theorem gap (small : ‖1 + star z‖ ≤ 1) : 1 ≤ ‖1-z‖ := by
  have g : ‖1+z‖ ≤ 1 := by simpa only [←norm_star (1+z),star_add,star_one] using small
  have e : ‖(1-z)+(1+z)‖ = 2 := by
    rw [show (1-z)+(1+z) = (2:ℂ) by ring]; norm_num
  linarith only [e,g,norm_add_le (1-z) (1+z)]

theorem phaseMass (perm : Equiv.Perm (Fin p)) (hk : k ≤ p)
    (hu : ‖z‖ = 1) (hs : ‖1 + star z‖ ≤ 1) : 1 ≤ Z k (phase perm z) := by
  let c : Fin k → Fin p := Fin.castLE hk
  let r := perm.symm ∘ c
  have ci : Function.Injective c := Fin.castLE_injective hk
  have ri : Function.Injective r := perm.symm.injective.comp ci
  let A := phase perm z
  have low (i j : Fin k) (lt : i < j) : (A.submatrix r c) i j = 0 := by
    unfold A
    rw [submatrix_apply,phaseEntry]
    have e : perm (r i) < c j := by rw [show perm (r i) = c i from perm.apply_symm_apply _];exact lt
    rw [ite_eq_left e]
  have diag (i : Fin k) : 1 ≤ ‖(A.submatrix r c) i i‖ := by
    unfold A
    rw [submatrix_apply,phaseEntry,show perm (r i) = c i from perm.apply_symm_apply _,
      ite_eq_right (lt_irrefl _),norm_mul,norm_pow,hu,one_pow,one_mul]
    exact gap hs
  let S := univ.image r
  let T := univ.image c
  have tc : T.card = k := by simp [T,card_image_of_injective _ ci]
  have a : ∀ s : Finset (Fin p), ∀ t : Finset (Fin p),
      0 ≤ if t.card=k then ‖minor A s t‖^2 else 0 := by
    intro s t; split <;> positivity
  unfold Z
  apply le_trans _ (single_le_sum (fun s _ => sum_nonneg (fun t _ => a s t)) (mem_univ S))
  apply le_trans _ (single_le_sum (fun t _ => a S t) (mem_univ T))
  rw [ite_eq_left tc,indexMinor A r c ri ci,lowerDet _ low,norm_prod]
  have h (U : Finset (Fin k)) : 1 ≤ ∏ i ∈ U, ‖(A.submatrix r c) i i‖ := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a l ha ih =>
      rw [prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (diag a) ih
  exact one_le_pow₀ (h univ)
#print axioms phaseMass
end
end BitScale.Recursion
