import FractionOuterCost
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale.Projected.Prices Base Channel
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H)
set_option maxHeartbeats 3000000
def sourceOK (q : Bool × Channel) (x : Global I D G H) :=
  access q x ∧ ∀ a g, x = ref a g true → q.1 = true

theorem propagateSource (q : Bool × Channel) {x y} (arc : ext T x y) (h : sourceOK q x) :
    sourceOK q y := by
  refine ⟨extendAccess T q arc h.1,?_⟩
  intro a g eq
  cases arc with
  | old => cases eq
  | new ar =>
    cases ar with
    | enter a g r z _ =>
      have p : q = (true,r) := h.1
      rw [p]
    | _ => cases eq

theorem outerCosts (q : Bool × Channel) {x y}
    (arc : ext T x y) (h : sourceOK q x) :
    fullP T q y ≤ fullP T q x + extPrice T (x,y) := by
  obtain ⟨h,onlyOuter⟩ := h
  cases arc with
  | old a => exact innerCosts T q a h
  | new a =>
    cases a with
    | start a i r u _ =>
      change q = (true,r) at h
      subst q
      cases u <;> simp [fullP,extRoot,pv,epot,extPrice]
    | enter a g r z _ =>
      change q = (true,r) at h
      subst q
      cases z <;> simp [fullP,extRoot,ref,epot,extPrice]
    | detour a i =>
      have s := sizeFacts T i
      have po := onlyOuter a (pr T a i) rfl
      rcases q with ⟨b,r⟩
      change b = true at po
      subst b
      change r ≠ A at h
      cases r <;> first | contradiction | simp [fullP,extPrice,pv,ref,epot,portal,privatePrice,row,lookup,BitScale.entry,↓reduceIte] <;> omega
    | firstG a u v _ g | firstV a u v _ g =>
      have l1 : high T u ≤ l T v := outerOrder _ _ _ g
      have f := sizeFacts T u
      have t := sizeFacts T v
      rcases q with ⟨b,r⟩
      cases b <;> cases r <;> simp [fullP,extPrice,pv,meet,epot,portal,privatePrice,row,lookup,BitScale.entry,e] <;> omega
    | nextG a u v z _ g =>
      have f : l T v ≤ l T z := (sizeFacts T v).2.1.trans (outerOrder _ _ _ g)
      unfold up at g
      rcases q with ⟨b,r⟩
      cases b <;> cases r <;> simp [fullP,extPrice,meet,epot,lookup,BitScale.entry,e] <;> omega
    | nextV a u v z _ g =>
      have f : high T u ≤ high T z := (outerOrder _ _ _ g).trans (sizeFacts T z).2.1
      unfold up at g
      rcases q with ⟨b,r⟩
      cases b <;> cases r <;> simp [fullP,extPrice,meet,epot,lookup,BitScale.entry,e] <;> omega
    | doneG a u v _ g | doneV a u v g =>
      have f := sizeFacts T u
      have t := sizeFacts T v
      rcases q with ⟨b,r⟩
      cases b <;> cases r <;> simp [fullP,extPrice,meet,finish,epot,lookup,BitScale.entry] <;> omega
    | emptyG a i | emptyV a i _ =>
      have f := sizeFacts T i
      have t := T.finalPos a i false
      have z := T.finalPos a i true
      rcases q with ⟨b,r⟩
      cases b <;> cases r <;> simp [fullP,extPrice,pv,finish,epot,portal,privatePrice,row,lookup,BitScale.entry] <;> omega
    | left id =>
      obtain ⟨u,v,_,z⟩ := sinkFee T q id _ (.inl rfl)
      rw [u,v];exact z
    | right id =>
      obtain ⟨u,v,_,z⟩ := sinkFee T q id _ (.inr rfl)
      rw [u,v];exact z

theorem rowLower (q : Bool × Channel) {x y p} (a : Walk (ext T) x y p)
    (h : sourceOK q x) : fullP T q y ≤ fullP T q x + cost (extPrice T) p := by
  induction a with
  | nil => simp [cost]
  | step g _ ih =>
    have z := ih (propagateSource T q g h)
    have u := outerCosts T q g h
    simp only [cost,List.map_cons,List.sum_cons] at *
    omega
#print axioms rowLower
end BitScale.Projected.Array
