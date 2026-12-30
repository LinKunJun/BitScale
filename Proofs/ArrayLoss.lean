import OuterComplete
import FractionVary
namespace BitScale.Projected.Array
open KleinSwap Fraction Sampling Finset
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H) (W : Wires T) (d0 : D)
abbrev Shift (T : ArrayData I D G H) := {s // T.allowed s}
abbrev Whole (T : ArrayData I D G H) := Fraction.Label (RowTag D) (CellTag D) I (Shift T)
def rawRequest : Whole T → Request (Global I D G H)
  | .inl (r,i) => rowRequest T W r i
  | .inr (c,i,s) => cellRequest T W d0 c i (i+s.val)
theorem rawWin (top : ∀ a j, 1 < T.finalRank a j false) (x : Whole T) :
    Wins (ext T) (extPrice T) (rawRequest T W d0 x) := by
  rcases x with ⟨r,i⟩|⟨c,i,s⟩
  · exact allRowsWin T top W i r
  · exact cellWin T W d0 c (i:=i) (j:=i+s.val) (by simpa [active] using s.property)

variable [Fintype I] [Fintype D] [Fintype (Shift T)] [Nonempty (Shift T)]
    [Fintype (Global I D G H)]
theorem rawLoss {E F : Type} [Fintype E] [Fintype F] [Nonempty E] [Nonempty F]
    (top : ∀ a j, 1 < T.finalRank a j false) (d b : ℕ)
    {P : Box I E} {Q : I → Box (Shift T) F} (sr : Strong P d) (sc : ∀ i, Strong (Q i) d)
    (rowAdj : ∀ i j, P.adj i j → ∃ a, same T a i j ∧ up T i j)
    (cellAdj : ∀ i j k, (Q i).adj j k → ∃ a, same T a (i+j.val) (i+k.val) ∧ up T (i+j.val) (i+k.val))
    (exponent : b*(8^d)^2 ≤ Fintype.card I * (Fintype.card (Shift T) - 8^d))
    (w : Edge (Global I D G H) → ℤ) (fit : Fits (ext T) w b)
    (p : Whole T → ℝ) (r : ℝ) (rp : 0 < r)
    (pr : ∀ a i, p (.inl (a,i)) = 1/(r*Fintype.card I))
    (pc : ∀ a i j, p (.inr (a,i,j)) = 1/(r*Fintype.card I*Fintype.card (Shift T))) :
    let bad := failureFlags (ext T) w (rawRequest T W d0)
    1 / (((4:ℝ)*32^d)^2 * r) < ∑ i ∈ univ.filter (fun i => bad i = true), p i := by
  classical
  let bad := failureFlags (ext T) w (rawRequest T W d0)
  have win (x : Whole T) (h : ¬ bad x = true) : Wins (ext T) w (rawRequest T W d0 x) := by
    simpa [bad,failureFlags] using h
  have row (i) (h : i ∉ missRows bad) : passed T W w i := by
    intro t
    exact win (.inl (t,i)) (fun e => h (mem_filter.mpr ⟨mem_univ _,t,e⟩))
  have cellOK (i) (s : Shift T) (h : s ∉ missCells bad i) (t) :
      Wins (ext T) w (cellRequest T W d0 t i (i+s.val)) :=
    win (.inr (t,i,s)) (fun e => h (mem_filter.mpr ⟨mem_univ _,t,e⟩))
  refine localFailureVary bad p r d rp pr pc sr sc inRoots rowNodes
    (fun i s => cellNodes (i+s.val)) (fun i h => rowsHit T (row i h))
    (fun i _ s h => cellComplete T W d0 (cellOK i s h)) ?_ ?_ b exponent fit
  · intro i _ j k hj hk e
    obtain ⟨a,s,l⟩ := cellAdj i j k e
    exact cellCross T W d0 (by simpa [active] using j.property) (cellOK i j hj) (cellOK i k hk) a s l
  · intro i j hi hj e
    obtain ⟨a,s,l⟩ := rowAdj i j e
    exact outerComplete T top W (row i hi) (row j hj) a s l
#print axioms rawLoss
end BitScale.Projected.Array
