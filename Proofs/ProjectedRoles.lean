import ProjectedSink

namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale BitScale.Projected.Prices Base Channel

inductive Role
 | VO | EV | EO | FE | FV | GF | GO | Xo | Yo | low | high | gA | gB | vA | vC
deriving DecidableEq

structure Plan (I D : Type) where
  first : Channel
  second : Channel
  left : Base I D
  right : Base I D
  tie : Bool
  chain : Bool

variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]

def plan (a : D) (i j : I) : Role → Plan I D
  | .VO => ⟨A,B,signal j .V,signal j .O,true,false⟩
  | .EV => ⟨A,C,signal j .E,signal j .V,true,false⟩
  | .EO => ⟨B,C,signal j .E,signal j .O,true,false⟩
  | .FE => ⟨A,B,signal j .F,signal j .E,true,false⟩
  | .FV => ⟨B,C,signal j .F,signal j .V,true,false⟩
  | .GF => ⟨A,C,signal j .G,signal j .F,true,false⟩
  | .GO => ⟨B,C,signal j .G,signal j .O,true,false⟩
  | .Xo => ⟨A,B,signal j .O,privateV i .o,true,false⟩
  | .Yo => ⟨A,C,signal j .O,privateV i .o,true,false⟩
  | .low => ⟨C,A,privateV i .l,signal j .V,false,false⟩
  | .high => ⟨A,C,privateV i .r,signal j .V,false,false⟩
  | .gA => ⟨A,A,final a j true,final a j true,false,true⟩
  | .gB => ⟨B,B,final a j true,final a j true,false,true⟩
  | .vA => ⟨A,A,final a j false,final a j false,false,true⟩
  | .vC => ⟨C,C,final a j false,final a j false,false,true⟩

def Allowed (p : Plan I D) (x : Base I D) := x=p.left ∨ x=p.right
def Requested (p : Plan I D) (r : Channel) (x : Base I D) :=
  (r=p.first ∧ (x=p.right ∨ (p.tie ∧ x=p.left))) ∨
  (r=p.second ∧ (x=p.left ∨ (p.tie ∧ x=p.right)))

variable (T : ArrayData I D G H)

def scheme : Scheme I D Role where
  allowed a u i j := Allowed (plan a i j u)
  own := by
    intro a u i j x acc
    rcases acc with rfl|rfl <;> cases u <;> simp [plan,Own]
  charge a u i j x :=
    if (plan a i j u).chain then 1 else 3*k T - potential T i (plan a i j u).first x

theorem chargesPositive (a : D) (u : Role) (i j : I) (x₀ : Base I D)
    (ok : Allowed (plan a i j u) x₀) :
    0 < (scheme T).charge a u i j x₀ := by
  have bound : 2 ≤ l T i ∧ l T i ≤ x T i j ∧ x T i j ≤ high T i ∧
      4*high T i < k T ∧ k T = 2 * 2^(T.M^2+7) := levels (T.small i) (T.small j)
  rcases ok with rfl|rfl <;> cases u <;>
    simp [scheme,plan,potential,lookup,signalPrice,privatePrice,cell,row,BitScale.entry] <;> omega

theorem fullPositive {x₀ y} (e : Aug T (scheme T) x₀ y) :
    0 < charge T (scheme T) (x₀,y) := by
  cases e with
  | old _ _ g => exact positive T g
  | last d q h =>
    obtain ⟨a,u,b⟩ := q
    obtain ⟨_,i,j,act,eq,ok,_⟩ := h
    change key T a i j = b at eq
    subst b
    rw [feeUnique _ _ _ _ act _ ok]
    exact chargesPositive T a u i j d ok

theorem comparePrices (a : D) (u : Role) (i j : I) :
    let p := plan a i j u
    let chosen := fun r x => potential T i r x + (scheme T).charge a u i j x
    chosen p.first p.left = chosen p.first p.right ∧
    chosen p.second p.left ≤ chosen p.second p.right ∧
    (p.tie → chosen p.second p.left = chosen p.second p.right) := by
  have bound : l T i ≤ x T i j ∧ x T i j ≤ high T i :=
    ⟨(levels (T.small i) (T.small j)).2.1,(levels (T.small i) (T.small j)).2.2.1⟩
  cases u <;>
    simp [scheme,plan,potential,lookup,signalPrice,privatePrice,cell,row,BitScale.entry] <;> omega

theorem best (a : D) (u : Role) {i j : I} (r : Channel) (x y : Base I D)
    (req : Requested (plan a i j u) r x) (hy : Allowed (plan a i j u) y) :
    potential T i r x + (scheme T).charge a u i j x ≤
      potential T i r y + (scheme T).charge a u i j y := by
  have z := comparePrices T a u i j
  dsimp only at z
  rcases req with ⟨rfl,rfl|⟨t,rfl⟩⟩|⟨rfl,rfl|⟨t,rfl⟩⟩ <;>
    rcases hy with rfl|rfl <;> first | exact le_rfl | exact z.1.le | exact z.1.ge | exact z.2.1 | exact (z.2.2 t).ge

theorem realRequests (a : D) (u : Role) {i j : I} (act : active T i j)
    (r : Channel) {x₀ : Base I D} {p : Route (Base I D)}
    (path : Walk (BaseArc T) (root i r) x₀ p)
    (eq : cost (fee T) p = potential T i r x₀)
    (req : Requested (plan a i j u) r x₀) :
    Optimal (Aug T (scheme T)) (charge T (scheme T))
      (.inl (root i r)) (.inr (a,u,key T a i j))
      (liftPath p ++ [(.inl x₀,.inr (a,u,key T a i j))]) := by
  refine weakWinner _ _ _ _ act r path eq ?_ (fun y hy => best _ _ _ r x₀ y req hy)
  change Allowed _ _
  unfold Allowed
  unfold Requested at req
  tauto
#print axioms realRequests
#print axioms fullPositive
end BitScale.Projected.Array
