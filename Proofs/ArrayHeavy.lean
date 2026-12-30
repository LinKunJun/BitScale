import ArrayPacket
namespace BitScale.Projected.Array
open KleinSwap Fraction Sampling Finset
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H) (W : Wires T) (d0 : D)
variable (Z : H → Prop)
variable [Fintype I] [Fintype D] [Fintype (Shift T)] [Nonempty (Shift T)]
    [Fintype (Global I D G H)]
variable [Fintype G] [Fintype H] [Fintype {z // Z z}] [Fintype {g // T.projected g}]
theorem packetHeavy (hf : ∀ a s, T.allowed s ↔ T.projected (T.coords a s).1 ∧ Z (T.coords a s).2) {E F : Type} [Fintype E] [Fintype F] [Nonempty E] [Nonempty F]
    (top : ∀ a j, 1 < T.finalRank a j false) (d b : ℕ)
    {P : Box I E} {Q : I → Box (Shift T) F} (sr : Strong P d) (sc : ∀ i, Strong (Q i) d)
    (rowAdj : ∀ i j, P.adj i j → ∃ a, same T a i j ∧ up T i j)
    (cellAdj : ∀ i j k, (Q i).adj j k → ∃ a, same T a (i+j.val) (i+k.val) ∧ up T (i+j.val) (i+k.val))
    (exponent : b*(8^d)^2 ≤ Fintype.card I * (Fintype.card (Shift T) - 8^d))
    : (packet T W d0 Z top hf).Heavy d b := by
  classical
  intro w fit
  let v := restrict (Sum.inl : Global I D G H → Reservoir I D G H) w
  have small : Fits (ext T) v b := fun x y a => fit _ _ (Suffix.Arc.old a)
  let bad := failureFlags (ext T) v (rawRequest T W d0)
  refine ⟨fun i => bad ((reorder T d0 Z hf).symm i),
    arrayMass T W d0 Z hf top d b sr sc rowAdj cellAdj exponent v small,?_⟩
  rintro ⟨r|c,h,s⟩ x y hit
  · have l := Suffix.recover (ext T) T.projected (stripe T W d0) w (r,h) x y.val y.property
      (allRowsWin T top W _ r).1 hit
    have z : Wins (ext T) v (rawRequest T W d0
        ((reorder T d0 Z hf).symm (select (A:=RowTag D) (D:=CellTag D) (.inl r,h,s) x y))) := l
    simpa only [bad,failureFlags,decide_eq_false_iff_not,not_not] using z
  · obtain ⟨a,t⟩ := cellPartEndpoints T W d0 Z c h s x y
    have win : Wins (Suffix.Arc (ext T) T.projected (stripe T W d0)) w
        (Suffix.old (cellPart T W d0 Z c h s x y)) := by
      simp only [Wins,Suffix.old,a,t]
      exact hit
    have l := Suffix.oldRecover (ext T) T.projected (stripe T W d0) w _
      (cellPartWinner T W d0 Z hf c h s x y).1 win
    have z : Wins (ext T) v (rawRequest T W d0
        ((reorder T d0 Z hf).symm (select (A:=RowTag D) (D:=CellTag D) (.inr c,h,s) x y))) := l
    simpa only [bad,failureFlags,decide_eq_false_iff_not,not_not] using z
#print axioms packetHeavy
end BitScale.Projected.Array
