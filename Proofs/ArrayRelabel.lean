import ArrayLoss
namespace BitScale.Projected.Array
open KleinSwap Sampling Finset
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H) (d0 : D) (Z : H → Prop)
    (hf : ∀ a s, T.allowed s ↔ T.projected (T.coords a s).1 ∧ Z (T.coords a s).2)
abbrev LocalLabel := Sampling.Label (RowTag D) (CellTag D) H G {z // Z z} {g // T.projected g}
def coordinate (a : D) : I ≃ H × G := (T.coords a).toEquiv.trans (Equiv.prodComm _ _)
def direction (a : D) (hf : ∀ a s, T.allowed s ↔ T.projected (T.coords a s).1 ∧ Z (T.coords a s).2) :
    Shift T ≃ {z // Z z} × {g // T.projected g} where
  toFun s := (⟨_,((hf a _).mp s.property).2⟩,⟨_,((hf a _).mp s.property).1⟩)
  invFun s := ⟨(T.coords a).symm (s.2.val,s.1.val),(hf a _).mpr
    (by simp [s.1.property,s.2.property])⟩
  left_inv s := by apply Subtype.ext;simp
  right_inv s := by ext <;> simp

def reorder (hf : ∀ a s, T.allowed s ↔ T.projected (T.coords a s).1 ∧ Z (T.coords a s).2) :
    Whole T ≃ LocalLabel T Z where
  toFun
    | .inl (r,i) => .inl (r,coordinate T (rowAxis d0 r) i)
    | .inr (c,i,s) => .inr (c,coordinate T (cellAxis d0 c) i,direction T Z (cellAxis d0 c) hf s)
  invFun
    | .inl (r,i) => .inl (r,(coordinate T (rowAxis d0 r)).symm i)
    | .inr (c,i,s) => .inr (c,(coordinate T (cellAxis d0 c)).symm i,(direction T Z (cellAxis d0 c) hf).symm s)
  left_inv := by rintro (⟨r,i⟩|⟨c,i,s⟩) <;> simp
  right_inv := by rintro (⟨r,i⟩|⟨c,i,s⟩) <;> simp
#print axioms reorder
end BitScale.Projected.Array
