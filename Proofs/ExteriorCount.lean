import ExteriorTensor
import BlockTriMinor
namespace BitScale.Occ
open Finset Matrix Minor
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X]
variable {S : Finset X} {a : ℕ}

def imageOf (x : Fin a → ↥S) := (univ : Finset (Fin a)).image (fun i => (x i).val)
theorem imageSpec (x : Fin a → ↥S) (inj : Function.Injective x) :
    imageOf x ∈ S.powersetCard a := by
  apply mem_powersetCard.mpr
  refine ⟨?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact (x i).property
  · unfold imageOf
    rw [card_image_of_injective _ (show Function.Injective (fun i => (x i).val) from Subtype.val_injective.comp inj), card_univ,Fintype.card_fin]

theorem imageCount (v : Finset X) (m : v ∈ S.powersetCard a) :
    ((univ.filter fun x : Fin a → ↥S => Function.Injective x).filter
      (fun x => imageOf x = v)).card = Fintype.card (Equiv.Perm (Fin a)) := by
  classical
  obtain ⟨sub,size⟩ := mem_powersetCard.mp m
  let e : ↥v ≃ Fin a := Fintype.equivFinOfCardEq (by simpa using size)
  let T := (univ.filter fun x : Fin a → ↥S => Function.Injective x).filter (fun x => imageOf x = v)
  let E := fun (y : Equiv.Perm (Fin a)) (j : Fin a) =>
    (⟨(e.symm (y j)).val,sub (e.symm (y j)).property⟩ : ↥S)
  have ok (y : Equiv.Perm (Fin a)) : E y ∈ T := by
    have inj : Function.Injective (E y) := by
      intro i j g
      exact y.injective (e.symm.injective (Subtype.ext (congrArg (fun z : ↥S => z.val) g)))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,inj⟩,?_⟩
    ext z
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (e.symm (y j)).property
    · intro h
      refine mem_image.mpr ⟨y.symm (e ⟨z,h⟩),mem_univ _,?_⟩
      simp [E]
  let V := fun y => (⟨E y,ok y⟩ : ↥T)
  have bij : Function.Bijective V := by
    constructor
    · intro i j g
      apply Equiv.ext
      intro l
      have h : E i l = E j l := congrFun (congrArg Subtype.val g) l
      exact e.symm.injective (Subtype.ext (congrArg (fun z : ↥S => z.val) h))
    · rintro ⟨x,h⟩
      obtain ⟨h1,eq⟩ := mem_filter.mp h
      have inject := (mem_filter.mp h1).2
      have mem (j : Fin a) : (x j).val ∈ v := by
        rw [←eq]
        exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
      let p := fun j => e ⟨(x j).val,mem j⟩
      have inj : Function.Injective p := fun _ _ g =>
        inject (Subtype.ext (congrArg (fun z : ↥v => z.val) (e.injective g)))
      let y := Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩
      refine ⟨y,Subtype.ext ?_⟩
      funext i
      apply Subtype.ext
      change (e.symm (e ⟨(x i).val,mem i⟩)).val = (x i).val
      simp
  have h := Fintype.card_congr (Equiv.ofBijective V bij)
  rw [Fintype.card_coe] at h
  exact h.symm
#print axioms imageCount
end
end BitScale.Occ
