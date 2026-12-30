import FractionTag
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale.Projected.Prices Base Channel
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H)
set_option maxHeartbeats 2000000

def fullP (q : Bool × Channel) : Global I D G H → ℤ
  | .inr (.sink id) => min
    (epot T q (four T id).x + settle T id (four T id).x)
    (epot T q (four T id).y + settle T id (four T id).y)
  | v => epot T q v

def access (q : Bool × Channel) : Global I D G H → Prop
  | .inl (.inl (.root _ r)) => q = (false,r)
  | .inr (.outer _ _ r) => q = (true,r)
  | .inr (.ref _ _ true) => q.2 ≠ A
  | _ => True

theorem sizeFacts (i : I) : 2 ≤ l T i ∧ l T i ≤ high T i ∧
    4*high T i < k T ∧ k T = 2 * 2^(T.M^2+7) := by
  obtain ⟨a,b,c,d,e⟩ := levels (T.small i) (T.small i)
  exact ⟨a,b.trans c,d,e⟩
theorem kpos : 1 < k T := by
  have h := sizeFacts T 0
  omega

theorem privateBound (q : Bool × Channel) (i : I) (u : Priv) :
    0 < epot T q (pv i u) ∧ epot T q (pv i u) ≤ k T + 1 := by
  have h := sizeFacts T i
  rcases q with ⟨b,r⟩
  cases b <;> cases r <;> cases u <;>
    simp [epot,pv,lookup,portal,privatePrice,row,BitScale.entry] <;> omega

theorem baseNonneg (q : Bool × Channel) (x : Base I D) :
    0 ≤ epot T q (.inl (.inl x)) := by
  cases x with
  | privateV i u => exact (privateBound T q i u).1.le
  | _ => exact le_rfl

theorem inPersonal (id : EqID I D) (x : Global I D G H)
    (a : x = (four T id).x ∨ x = (four T id).y) :
    (∃ i u, x = pv i u) ∨ (∃ b g z, x = ref b g z) := by
  rcases id with i|⟨a,i,j⟩
  · rcases a with rfl|rfl <;> exact .inl ⟨_,_,rfl⟩
  · have f : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases f with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases a with rfl|rfl <;>
      first | exact .inl ⟨_,_,rfl⟩ | exact .inr ⟨_,_,_,rfl⟩

theorem sinkFee (q : Bool × Channel) (id : EqID I D) (x : Global I D G H)
    (a : x = (four T id).x ∨ x = (four T id).y) :
    extPrice T (x,shut id) = settle T id x ∧ fullP T q x = epot T q x ∧
      0 < settle T id x ∧
      fullP T q (shut id) ≤ epot T q x + settle T id x := by
  obtain ⟨u,v,g⟩ : extPrice T (x,shut id) = settle T id x ∧ fullP T q x = epot T q x ∧
      epot T (mode (four T id).u) x ≤ k T + 1 := by
    rcases inPersonal T id x a with ⟨i,u,rfl⟩|⟨b,g,z,rfl⟩
    · cases u <;> exact ⟨rfl,rfl,(privateBound T _ i _).2⟩
    · cases z <;> exact ⟨rfl,rfl,by have := kpos T; simp [epot,ref] <;> omega⟩
  refine ⟨u,v,by unfold settle;have := kpos T;omega,?_⟩
  rcases a with rfl|rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem extPositive (top : ∀ a j, 1 < T.finalRank a j false)
    {x y} (arc : ext T x y) : 0 < extPrice T (x,y) := by
  cases arc with
  | old a => exact fullPositive T a
  | new a =>
    cases a with
    | start a i r u _ => exact (privateBound T (true,r) i u).1
    | enter a g r z _ =>
      have := kpos T
      cases z <;> simp [extPrice,extRoot,ref,epot] <;> omega
    | detour a i =>
      have := sizeFacts T i
      change 0 < k T / 2 - high T i
      omega
    | firstG | firstV => simp [extPrice,pv,meet,e]; omega
    | nextG a u v z _ g | nextV a u v z _ g =>
      unfold up at g
      simp [extPrice,meet,e];omega
    | doneG _ _ _ _ g | doneV _ _ _ g => exact sub_pos.mpr g
    | emptyG => exact T.finalPos _ _ _
    | emptyV _ _ g => exact sub_pos.mpr g
    | left id =>
      have g := sinkFee T (false,A) id _ (.inl rfl)
      rw [g.1];exact g.2.2.1
    | right id =>
      have g := sinkFee T (false,A) id _ (.inr rfl)
      rw [g.1];exact g.2.2.1

theorem extendAccess (q : Bool × Channel) {x y} (arc : ext T x y) (h : access q x) :
    access q y := by
  cases arc with
  | old a =>
    cases a with
    | last => trivial
    | old _ _ g => cases g <;> trivial
  | new a =>
    cases a with
    | enter a g r z ok =>
      change q = (true,r) at h
      subst q
      cases z
      · trivial
      · exact ok rfl
    | _ => trivial

theorem innerCosts (q : Bool × Channel) {x y}
    (arc : Aug T (scheme T) x y) (h : access q (.inl x)) :
    fullP T q (.inl y) ≤ fullP T q (.inl x) + extPrice T (.inl x,.inl y) := by
  have ne := fullPositive T arc
  cases arc with
  | last d t _ => exact add_nonneg (baseNonneg T q d) ne.le
  | old x y g =>
    change epot T q (.inl (.inl y)) ≤ epot T q (.inl (.inl x)) + fee T (x,y)
    cases g with
    | personal i r m _ =>
      change q = (false,r) at h
      subst q
      cases m <;> simp [epot,fee,potential,portal]
    | forward i | back i =>
      have b := (sizeFacts T i).1
      rcases q with ⟨g,r⟩
      cases r <;> simp [epot,fee,portal,lookup,privatePrice,row,BitScale.entry] <;> omega
    | _ => exact add_nonneg (baseNonneg T q _) ne.le

#print axioms extPositive
#print axioms innerCosts
end BitScale.Projected.Array
