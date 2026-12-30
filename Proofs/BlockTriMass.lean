import BlockTriDefs

namespace BitScale.Minor
open Matrix Finset Real
noncomputable section
variable {b p k : ℕ}

theorem pick_sum (M : Matrix (Fin p) (Fin p) ℂ) (k : ℕ) :
    (∑ a : Pick p k, ‖minor M a.1.val a.2.val‖^2) = Z k M := by
  rw [Fintype.sum_prod_type,Z,←Fintype.sum_subtype_add_sum_subtype (fun s : Finset (Fin p) => s.card=k)]
  have ez (s : {s : Finset (Fin p) // ¬ s.card = k}) :
      (∑ t : Finset (Fin p), if t.card = k then ‖minor M s.val t‖^2 else 0) = 0 := by
    apply sum_eq_zero
    intro t _
    by_cases h : t.card = k
    · simp [minor,h,s.property]
    · simp [h]
  simp only [ez,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro i _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun t : Finset (Fin p) => t.card=k)
    (fun t => if t.card = k then ‖minor M i.val t‖^2 else (0:ℝ))]
  have a (t : {s : Finset (Fin p) // s.card = k}) : t.val.card = k := t.property
  have c (t : {s : Finset (Fin p) // ¬ s.card = k}) : t.val.card ≠ k := t.property
  simp only [a,c,↓reduceIte,sum_const_zero,add_zero]

theorem selectionMass_sum (M : Family b p) (k : ℕ) :
    (∑ t : Table b p k, selectionMass M t) = ∏ j, Z k (M j) := by
  have e := Fintype.prod_sum (κ := fun _ : Fin b => Pick p k)
    (fun j t => ‖minor (M j) t.1.val t.2.val‖^2)
  simp only [pick_sum] at e
  exact e.symm

theorem occupied_sum {I : Type} [Fintype I] [DecidableEq I]
    (W : Matrix (Blocks b p) (Blocks b p) ℂ)
    (occ : Finset (Blocks b p) → I) (K : ℕ) :
    ∑ i, occupied W occ K i = Z K W := by
  unfold occupied Z
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  by_cases e : t.card = K <;> simp [e]

theorem selectionMass_nonneg (M : Family b p) (t : Table b p k) :
    0 ≤ selectionMass M t := prod_nonneg fun _ _ => sq_nonneg _

#print axioms selectionMass_sum
#print axioms occupied_sum
end
end BitScale.Minor
