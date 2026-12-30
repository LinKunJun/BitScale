import OuterWires
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale.Projected.Prices Base Channel
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H)
set_option maxHeartbeats 4000000
def fired (s m : Global I D G H) : Prop :=
  sourceOK (mode s) s ∧ fullP T (mode s) s = 0 ∧ ext T s m ∧
    extPrice T (s,m) = epot T (mode s) m

theorem personalF (i : I) (r : Channel) (v : Priv) (h : v = .z → r ≠ A) :
    fired T (orig i r) (pv i v) := by
  refine ⟨⟨rfl,fun _ _ e => by cases e⟩,rfl,.old (.old _ _ (.personal i r v h)),?_⟩
  cases v <;> rfl

theorem outerF (a : D) (i : I) (r : Channel) (v : Priv) (h : v ≠ .z) :
    fired T (extRoot a (pr T a i) r) (pv i v) :=
  ⟨⟨rfl,fun _ _ e => by cases e⟩,rfl,.new (.start a i r v h),rfl⟩

theorem refF (a : D) (g : G) (r : Channel) (v : Bool) (h : v = true → r ≠ A) :
    fired T (extRoot a g r) (ref a g v) :=
  ⟨⟨rfl,fun _ _ e => by cases e⟩,rfl,.new (.enter a g r v h),rfl⟩

theorem firedEq (id : EqID I D) (u v : Bool) :
    fired T (Fraction.choose u (four T id).u (four T id).v)
      (Fraction.choose v (four T id).x (four T id).y) := by
  cases id with
  | local0 i => cases u <;> cases v <;> exact personalF T i _ _ (by simp)
  | link a i j =>
    have f : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases f with rfl|rfl|rfl|rfl|rfl|rfl <;> cases u <;> cases v <;>
      first | exact personalF T i _ _ (by simp)
            | exact outerF T a i _ _ (by simp)
            | exact refF T a (pr T a i) _ _ (by simp)

theorem tiedEq (id : EqID I D) (u : Bool) :
    let q := mode (Fraction.choose u (four T id).u (four T id).v)
    epot T q (four T id).x + settle T id (four T id).x =
    epot T q (four T id).y + settle T id (four T id).y := by
  cases u
  · simp [Fraction.choose,settle]
  · cases id with
    | local0 i => simp [Fraction.choose,four,mode,orig,pv,epot,lookup,portal,privatePrice,row,BitScale.entry,settle]
    | link a i j =>
      have f : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
      rcases f with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [Fraction.choose,four,Fraction.rowFour,inRoots,outRoots,rowNodes,mode,orig,pv,
          extRoot,ref,epot,lookup,portal,privatePrice,row,BitScale.entry,settle] <;> omega

theorem eqWins (id : EqID I D) (u v : Bool) :
    Sampling.Wins (ext T) (extPrice T) (eqRequest T id u v) := by
  obtain ⟨ac,base,edge,price⟩ := firedEq T id u v
  have z := tiedEq T id u
  let s := Fraction.choose u (four T id).u (four T id).v
  let m := Fraction.choose v (four T id).x (four T id).y
  have g : ext T m (shut id) := by
    cases v
    · exact .new (.left id)
    · exact .new (.right id)
  have r := (sinkFee T (mode s) id m (by cases v;exact .inl rfl;exact .inr rfl)).1
  refine ⟨.step edge (.step g (.nil _)),?_⟩
  intro p h
  have y := rowLower T (mode s) h ac
  change fullP T (mode s) (shut id) ≤ fullP T (mode s) s + cost (extPrice T) p at y
  change cost (extPrice T) (Two s m (shut id)) ≤ _
  change extPrice T (s,m) = epot T (mode s) m at price
  change fullP T (mode s) s = 0 at base
  rw [base,zero_add] at y
  simp only [Two,cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,price,r]
  apply le_trans _ y
  unfold shut fullP
  change epot T (mode s) _ + _ = epot T (mode s) _ + _ at z
  cases v <;> simp only [m,Fraction.choose,↓reduceIte,Bool.false_eq_true,z,min_self,le_refl]
#print axioms eqWins
end BitScale.Projected.Array
