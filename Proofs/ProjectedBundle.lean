import ProjectedHits
import FractionTag
import SamplingInterface
namespace BitScale.Projected.Array
open KleinSwap Sampling
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H) (W : Wires T) (d0 : D) (hOk : H → Prop)

def physical (tag : CellTag D) (hidden : H) (x : G) :=
  (T.coords (cellAxis d0 tag)).symm (x,hidden)

def cellPart (tag : CellTag D) (hidden : H) (hs : {h // hOk h})
    (x : G) (y : {y // T.projected y}) :=
  let i := physical T d0 tag hidden x
  let s := physical T d0 tag hs.val y.val
  cellRequest T W d0 tag i (i+s)

theorem cellPartEndpoints (tag : CellTag D) (hidden : H) (hs : {h // hOk h})
    (x : G) (y : {y // T.projected y}) :
    (cellPart T W d0 hOk tag hidden hs x y).s = cellEnter T d0 tag hidden x ∧
    (cellPart T W d0 hOk tag hidden hs x y).t =
      cellExit T d0 tag hidden hs.val (x+(y.val+y.val)) := by
  unfold cellPart; dsimp only
  rw [cellStarts,cellEnds]
  simp [physical,pr,add_assoc]

variable (fit : ∀ a s, T.allowed s ↔ T.projected (T.coords a s).1 ∧ hOk (T.coords a s).2)

include fit in
theorem cellPartWinner (tag : CellTag D) (hidden : H) (hs : {h // hOk h})
    (x : G) (y : {y // T.projected y}) :
    Wins (ext T) (extPrice T) (cellPart T W d0 hOk tag hidden hs x y) := by
  unfold cellPart
  apply cellWin
  unfold active
  rw [add_sub_cancel_left,fit (cellAxis d0 tag)]
  simp [physical,y.property,hs.property]

abbrev Setup (D H : Type) (good : H → Prop) := Setting (RowTag D) (CellTag D) H {h // good h}

theorem cellRecover (tag : CellTag D) (i s : I) (ok : T.allowed s)
    (hf : ∀ a s, T.allowed s ↔ T.projected (T.coords a s).1 ∧ hOk (T.coords a s).2) :
    let a := cellAxis d0 tag
    let hit := (hf a s).mp ok
    cellPart T W d0 hOk tag (T.coords a i).2 ⟨(T.coords a s).2,hit.2⟩
      (T.coords a i).1 ⟨(T.coords a s).1,hit.1⟩ = cellRequest T W d0 tag i (i+s) := by
  simp [cellPart,physical]
#print axioms cellPartWinner
#print axioms cellRecover
end BitScale.Projected.Array
