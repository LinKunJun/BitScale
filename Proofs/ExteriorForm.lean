import ExteriorCount
namespace BitScale.Occ
open Finset Matrix Minor
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X]
variable {S u t : Finset X} {a : ℕ}
abbrev N (u : Finset X) (a : ℕ) := ↥u ⊕ Fin a
def columns (size : u.card+a=t.card) : N u a ≃ Fin t.card :=
  Fintype.equivFinOfCardEq (by simpa [N] using size)

def dataM (W : Matrix X X ℂ) (size : u.card+a=t.card)
    (f : Fin a → X → ℂ) : Matrix (N u a) (N u a) ℂ :=
  Matrix.of fun i j => Sum.elim (fun x : ↥u => W x.val) f i (enum t rfl (columns size j))

theorem detExteriorLinear (W : Matrix X X ℂ) (size : u.card+a=t.card)
    (f : Fin a → X → ℂ) (i : Fin a) :
    ∃ l : (X → ℂ) →ₗ[ℂ] ℂ, ∀ v, (dataM W size (Function.update f i v)).det = l v := by
  let M := dataM W size f
  let r := fun (v : X → ℂ) (j : N u a) => v (enum t rfl (columns size j))
  let L : (X → ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun v => (M.updateRow (.inr i) (r v)).det
    map_add' := by intro x y; exact det_updateRow_add M _ (r x) (r y)
    map_smul' := by intro c x; exact det_updateRow_smul M _ c (r x) }
  refine ⟨L,fun v => congrArg Matrix.det ?_⟩
  change dataM W size (Function.update f i v) = M.updateRow (.inr i) (r v)
  ext x y
  rcases x with x|x
  · rw [updateRow_ne (by simp : (Sum.inl x : N u a) ≠ Sum.inr i)]
    rfl
  · by_cases eq : x=i
    · subst x
      rw [updateRow_self]
      change Function.update f i v i _ = v _
      rw [Function.update_self]
    · rw [updateRow_ne (show (Sum.inr x : N u a) ≠ Sum.inr i from fun h => eq (Sum.inr.inj h))]
      change Function.update f i v x _ = f x _
      rw [Function.update_of_ne eq]
def selTuple (u : Finset X) (x : Fin a → ↥S) : N u a → X :=
  Sum.elim Subtype.val (fun j => (x j).val)

theorem detTuple (W Y : Matrix X X ℂ) (size : u.card+a=t.card) (dis : Disjoint u S)
    (fixed : ∀ i ∈ u, W i = Y i) (x : Fin a → ↥S) (inj : Function.Injective x) :
    ‖(dataM W size (fun i => Y (x i))).det‖ = ‖minor Y (u ∪ imageOf x) t‖ := by
  let f := selTuple u x
  let v := u ∪ imageOf x
  have vv := mem_powersetCard.mp (imageSpec x inj)
  have e : v.card = t.card := by
    unfold v
    rw [card_union_of_disjoint (Disjoint.mono_right vv.1 dis),vv.2,size]
  have m (i : N u a) : f i ∈ v := by
    rcases i with i|i
    · exact mem_union.mpr (.inl i.property)
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  have sep (z : ↥u) (i : Fin a) : z.val ≠ (x i).val :=
    fun g => disjoint_left.mp dis z.property (g.symm ▸ (x i).property)
  have fi : Function.Injective f := by
    rintro (j|j) (l|l) eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact (sep j l eq).elim
    · exact (sep l j eq.symm).elim
    · exact congrArg Sum.inr (inj (Subtype.ext eq))
  let A : ↥v ≃ Fin t.card := Fintype.equivFinOfCardEq (by simpa using e)
  let r : N u a ≃ Fin t.card := Equiv.ofBijective (fun i => A ⟨f i,m i⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun i j h => fi (congrArg Subtype.val (A.injective h)),?_⟩
    simp [N,size])
  have re : enum v e ∘ r = f := by
    funext i
    exact congrArg Subtype.val (A.symm_apply_apply ⟨f i,m i⟩)
  rw [minor,dite_eq_left e,← norm_reindex r.symm (columns size).symm,Equiv.symm_symm,
    Equiv.symm_symm,submatrix_submatrix]
  change _ = ‖(Y.submatrix (enum v e ∘ r) _).det‖
  rw [re]
  apply congrArg norm
  apply congrArg Matrix.det
  ext i j
  rcases i with i|i
  · simp only [dataM,Matrix.of_apply,f,selTuple,Sum.elim_inl,submatrix_apply,Function.comp_apply]
    rw [fixed i.val i.property]
  · rfl
#print axioms detTuple
end
end BitScale.Occ
