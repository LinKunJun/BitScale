import StepEnd
namespace BitScale.Projected.Array
open KleinSwap Sampling Finset
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H) (W : Wires T) (d0 : D) (Z : H → Prop)
abbrev Reservoir (I D G H : Type) := Suffix.Space (Global I D G H) (RowTag D × H) G
def stripe (t : RowTag D × H) (v : G) := rowRequest T W t.1 ((coordinate T (rowAxis d0 t.1)).symm (t.2,v))
theorem stripePin (t : RowTag D × H) (x u : G) (p)
    (h : Walk (ext T) (stripe T W d0 t x).s (stripe T W d0 t u).t p) : x = u := by
  have eq := rowMotion T W d0 t.1 ((coordinate T (rowAxis d0 t.1)).symm (t.2,x))
    ((coordinate T (rowAxis d0 t.1)).symm (t.2,u)) h
  simpa [pr,coordinate] using eq

def startPt (t : Setup D H Z) (x : G) : Reservoir I D G H :=
  match t.1 with
  | .inl r => .inl (stripe T W d0 (r,t.2.1) x).s
  | .inr c => .inl (cellEnter T d0 c t.2.1 x)
def endPt (t : Setup D H Z) (x : G) : Reservoir I D G H :=
  match t.1 with
  | .inl r => .inr ((r,t.2.1),true,x)
  | .inr c => .inl (cellExit T d0 c t.2.1 t.2.2.val x)
def leg (t : Setup D H Z) (x : G) (y : {g // T.projected g}) : Request (Reservoir I D G H) :=
  match t.1 with
  | .inl r => Suffix.extended (stripe T W d0) (r,t.2.1) x y.val
  | .inr c => Suffix.old (cellPart T W d0 Z c t.2.1 t.2.2 x y)

noncomputable def packet (top : ∀ a j, 1 < T.finalRank a j false)
    (hf : ∀ a s, T.allowed s ↔ T.projected (T.coords a s).1 ∧ Z (T.coords a s).2) :
    Packet (RowTag D) (CellTag D) H {h // Z h} G (Reservoir I D G H) T.projected where
  G := Suffix.Arc (ext T) T.projected (stripe T W d0)
  w := Suffix.weight (extPrice T)
  pos := by
    intro u v h
    cases h with
    | old a => exact extPositive T top a
    | first | second => exact one_pos
  L := startPt T W d0 Z
  E := endPt T d0 Z
  li := by
    rintro ⟨r|c,h,s⟩ x y e
    · exact stripePin T W d0 (r,h) x y _ (by
        have z : (stripe T W d0 (r,h) x).s = (stripe T W d0 (r,h) y).s := Sum.inl.inj e
        rw [z];exact (allRowsWin T top W _ r).1)
    · exact cellEnterInj T d0 c h (Sum.inl.inj e)
  ei := by
    rintro ⟨r|c,h,s⟩ x y e
    · exact (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj e)).2).2
    · exact cellExitInj T d0 c h s.val (Sum.inl.inj e)
  part := fun t x y => (leg T W d0 Z t x y).path
  win := by
    rintro ⟨r|c,h,s⟩ x y
    · exact Suffix.wins (ext T) T.projected (stripe T W d0) (w:=extPrice T) (r,h) x y.val y.property
        (allRowsWin T top W _ r) (stripePin T W d0 _ x)
    · have v := Suffix.oldWins (ext T) T.projected (stripe T W d0) (extPrice T) _
        (cellPartWinner T W d0 Z hf c h s x y)
      obtain ⟨a,b⟩ := cellPartEndpoints T W d0 Z c h s x y
      simp only [Wins,Suffix.old,a,b] at v
      exact v
  displacement := by
    rintro ⟨r|c,h,s⟩ x z p a
    · obtain ⟨u,y,v,q,b,d,e,t,_⟩ := Suffix.lastTwo (ext T) T.projected (stripe T W d0)
        (extPrice T) (s:=(stripe T W d0 (r,h) x).s) (r:=(r,h)) (t:=z) a
      rw [←stripePin T W d0 (r,h) x u q t] at e
      exact ⟨y,v,b,d,e⟩
    · obtain ⟨q,l,_⟩ := Suffix.pull (ext T) T.projected (stripe T W d0)
        (s:=cellEnter T d0 c h x) (t:=cellExit T d0 c h s.val z) a
      exact cellMotion T d0 c h s.val x z l
#print axioms packet
end BitScale.Projected.Array
