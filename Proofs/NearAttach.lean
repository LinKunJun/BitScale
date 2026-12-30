import NearFeeds
namespace BitScale.Digits
open Fraction KleinSwap
variable {b : ℕ} {D : Finset ℕ}
theorem prefixPrice (i j : Idx b) (r : RowTag) :
    Exact (outsideM (rowStart r)) (view (source (D:=D) (rt i r j))) (view (rowSource (D:=D) i r)) := by
  change Exact (outsideM (rowStart r)) (.pre j (rowStart r)) (view (rootSix (roots (D:=D) i) topRoots (rowStart r)))
  generalize rowStart r = k
  rcases rSix k with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [rootSix,roots,topRoots,Exact,Safe,charge,usable,phi,raw,outsideM,er,ir] <;>
    intros <;> subst_vars <;> decide
theorem rowLast (i j : Idx b) (r : RowTag) (q : Mode b) :
    Exact q (view (((concreteArray b D).row i r).2)) (view (terminal (D:=D) (rt i r j))) := by
  change Exact q (view (((concreteArray b D).row i r).2)) (.rowEnd i r)
  have eq : view (((concreteArray b D).row i r).2) = rowBefore i r := by
    rcases r with (_|_)|⟨d,u,v⟩|t
    · rfl
    · rfl
    · rfl
    · rcases rFour t with rfl|rfl|rfl|rfl <;> rfl
  rw [eq]
  rcases r with (_|_)|⟨d,u,v⟩|t <;> simp [rowBefore,Exact,Safe,phi,charge,usable]
theorem cellLast (i j : Idx b) (r : CellTag) (q : Mode b) :
    Exact q (view (((concreteArray b D).cell i j r).2)) (view (terminal (D:=D) (ct i j r))) := by
  let s := terminalKey i j r
  change Exact q (view (((concreteArray b D).cell i j r).2)) (.cellEnd (terminalKey i j r) r)
  have eq : view (((concreteArray b D).cell i j r).2) = cellBefore (terminalKey i j r) r := by
    rcases r with ⟨d,u,v⟩|⟨a,c⟩|⟨(_|_),v⟩|t
    · rfl
    · rfl
    · rfl
    · rfl
    · have p : (⟨(keyColumn (phys i j)).val % M b,Nat.mod_lt _ (mp b)⟩ : Physical b) = phys i j :=
        Fin.ext (Nat.mod_eq_of_lt (phys i j).isLt)
      simp only [cellBefore,terminalKey,p]
      rcases rFour t with rfl|rfl|rfl|rfl <;> rfl
  rw [eq]
  rcases r with ⟨d,u,v⟩|⟨a,c⟩|⟨(_|_),v⟩|t <;>
    simp [cellBefore,Exact,Safe,phi,charge,usable]
#print axioms cellLast
end BitScale.Digits
