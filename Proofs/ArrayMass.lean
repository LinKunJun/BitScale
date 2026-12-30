import ArrayRelabel
namespace BitScale.Projected.Array
open KleinSwap Fraction Sampling Finset
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H) (W : Wires T) (d0 : D)
variable (Z : H → Prop)
variable [Fintype I] [Fintype D] [Fintype (Shift T)] [Nonempty (Shift T)]
    [Fintype (Global I D G H)]
variable [Fintype G] [Fintype H] [Fintype {z // Z z}] [Fintype {g // T.projected g}]
theorem arrayMass (hf : ∀ a s, T.allowed s ↔ T.projected (T.coords a s).1 ∧ Z (T.coords a s).2) {E F : Type} [Fintype E] [Fintype F] [Nonempty E] [Nonempty F]
    (top : ∀ a j, 1 < T.finalRank a j false) (d b : ℕ)
    {P : Box I E} {Q : I → Box (Shift T) F} (sr : Strong P d) (sc : ∀ i, Strong (Q i) d)
    (rowAdj : ∀ i j, P.adj i j → ∃ a, same T a i j ∧ up T i j)
    (cellAdj : ∀ i j k, (Q i).adj j k → ∃ a, same T a (i+j.val) (i+k.val) ∧ up T (i+j.val) (i+k.val))
    (exponent : b*(8^d)^2 ≤ Fintype.card I * (Fintype.card (Shift T) - 8^d))
    (w : Edge (Global I D G H) → ℤ) (fit : Fits (ext T) w b)
    : let bad := failureFlags (ext T) w (rawRequest T W d0)
      epsilon (RowTag D) (CellTag D) d ≤
        ∑ j ∈ univ.filter (fun j => bad ((reorder T d0 Z hf).symm j) = true), probabilityMass j := by
  classical
  let r := (Fintype.card (RowTag D):ℝ) + Fintype.card (CellTag D)
  let perm := reorder T d0 Z hf
  let p := fun i => probabilityMass (perm i)
  have rp : 0 < r := by
    have h := Fintype.card_pos_iff.mpr (show Nonempty (RowTag D) from ⟨.inl false⟩)
    unfold r;positivity
  have ci := Fintype.card_congr (coordinate T d0)
  have cs := Fintype.card_congr (direction T Z d0 hf)
  have pr (a i) : p (.inl (a,i)) = 1/(r*Fintype.card I) := by
    simp only [p,perm,reorder,Equiv.coe_fn_mk,probabilityMass,r,ci,Fintype.card_prod,Nat.cast_mul,mul_assoc]
  have pc (a i j) : p (.inr (a,i,j)) = 1/(r*Fintype.card I*Fintype.card (Shift T)) := by
    simp only [p,perm,reorder,Equiv.coe_fn_mk,probabilityMass,r,ci,cs,Fintype.card_prod,Nat.cast_mul,mul_assoc]
  have z := rawLoss T W d0 top d b sr sc rowAdj cellAdj exponent w fit p r rp pr pc
  apply z.le.trans
  apply le_of_eq
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv perm
  intro i
  simp only [p,show reorder T d0 Z hf = perm by rfl,Equiv.symm_apply_apply]
#print axioms arrayMass
end BitScale.Projected.Array
