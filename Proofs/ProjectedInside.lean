import FractionOuter
import ProjectedOrder
import SamplingGlobal
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale.Projected.Prices Base Channel Sampling
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]

abbrev CellTag (D : Type) := (Fin 9 × Bool × Bool) ⊕ (Bool × Bool) ⊕ (D × Bool × Bool)
def cellAxis (d0 : D) : CellTag D → D
  | .inr (.inr (d,_,_)) => d
  | _ => d0
def equation : Fin 9 → Role
  | 0 => .VO
  | 1 => .EV
  | 2 => .EO
  | 3 => .FE
  | 4 => .FV
  | 5 => .GF
  | 6 => .GO
  | 7 => .Xo
  | 8 => .Yo

def chainId : Bool → Bool → Role
  | true,false => .gA
  | true,true => .gB
  | false,false => .vA
  | false,true => .vC

def cellId : CellTag D → Role
  | .inl (e,_,_) => equation e
  | .inr (.inl (b,_)) => if b then .high else .low
  | .inr (.inr (_,b,c)) => chainId b c

def channel (d0 : D) : CellTag D → Channel
  | .inl (e,b,_) =>
    let z := plan d0 () () (equation e)
    if b then z.second else z.first
  | .inr (.inl (_,b)) => if b then C else A
  | .inr (.inr (_,b,c)) => if c then (if b then B else C) else A

def gate (d0 : D) (i j : I) : CellTag D → Base I D
  | .inl (e,_,b) => if b then (plan d0 i j (equation e)).right else (plan d0 i j (equation e)).left
  | .inr (.inl (false,b)) => if b then signal j .V else privateV i .l
  | .inr (.inl (true,b)) => if b then privateV i .r else signal j .V
  | .inr (.inr (a,b,_)) => final a j b

variable (T : ArrayData I D G H)
def cellPre (W : Wires T) (d0 : D) (i j : I) (tag : CellTag D) : Route (Base I D) :=
  match tag with
  | .inr (.inr (a,b,_)) =>
      feed i j b (channel d0 tag) ++ wirePath a j b (W.stages a j b)
  | _ => [(root i (channel d0 tag),gate d0 i j tag)]

def cellRequest (W : Wires T) (d0 : D) (tag : CellTag D) (i j : I) :
    Sampling.Request (Global I D G H) :=
  let a := cellAxis d0 tag
  let sink := (a,cellId tag,key T a i j)
  ⟨orig i (channel d0 tag),.inl (.inr sink),
    into (liftPath (cellPre T W d0 i j tag) ++ [(.inl (gate d0 i j tag),.inr sink)])⟩

def cellEnter (d0 : D) (tag : CellTag D) (hidden : H) (v : G) : Global I D G H :=
  orig ((T.coords (cellAxis d0 tag)).symm (v,hidden)) (channel d0 tag)
def cellExit (_T : ArrayData I D G H) (d0 : D) (tag : CellTag D) (hidden step : H) (v : G) :
    Global I D G H := .inl (.inr (cellAxis d0 tag,cellId tag,v,hidden,step))

theorem cellStarts (W : Wires T) (d0 : D) (tag : CellTag D) (i j : I) :
    (cellRequest T W d0 tag i j).s =
      cellEnter T d0 tag (T.coords (cellAxis d0 tag) i).2 (pr T (cellAxis d0 tag) i) := by
  simp [cellRequest,cellEnter,pr]

theorem cellEnds (W : Wires T) (d0 : D) (tag : CellTag D) (i s : I) :
    (cellRequest T W d0 tag i (i+s)).t =
      cellExit T d0 tag (T.coords (cellAxis d0 tag) i).2 (T.coords (cellAxis d0 tag) s).2
        (pr T (cellAxis d0 tag) i + pr T (cellAxis d0 tag) s + pr T (cellAxis d0 tag) s) := by
  simp [cellRequest,cellExit,pr,key,exitKey]

theorem cellMotion (d0 : D) (tag : CellTag D) (hidden step : H) (v z : G) {p}
    (path : Walk (ext T) (cellEnter T d0 tag hidden v) (cellExit T d0 tag hidden step z) p) :
    ∃ x y, T.projected x ∧ T.projected y ∧ z = v+x+y := by
  let a := cellAxis d0 tag
  let i := (T.coords a).symm (v,hidden)
  obtain ⟨q,h,_⟩ := pullback T path
  change Walk (Aug T (scheme T)) (.inl (root i (channel d0 tag))) (.inr (a,cellId tag,z,hidden,step)) q at h
  have eq : T.coords a i = (v,hidden) := (T.coords a).apply_symm_apply _
  have first : pr T a i = v := congrArg Prod.fst eq
  have second : (T.coords a i).2 = hidden := congrArg Prod.snd eq
  rw [←second] at h
  rw [←first]
  exact allDisplacements T (scheme T) h

theorem nine (e : Fin 9) :
    e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 := by omega

theorem cellWant (d0 : D) (tag : CellTag D) (i j : I) :
    Requested (plan (cellAxis d0 tag) i j (cellId tag)) (channel d0 tag) (gate d0 i j tag) := by
  rcases tag with ⟨e,b,c⟩|⟨b,c⟩|⟨a,b,c⟩
  · rcases nine e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      cases b <;> cases c <;> simp [cellAxis,cellId,equation,channel,gate,Requested,plan]
  · cases b <;> cases c <;> simp [cellAxis,cellId,channel,gate,Requested,plan]
  · cases b <;> cases c <;> simp [cellAxis,cellId,chainId,channel,gate,Requested,plan]

theorem localCellWinner (W : Wires T) (d0 : D) (tag : CellTag D) {i j : I}
    (act : active T i j) :
    Optimal (Aug T (scheme T)) (charge T (scheme T))
      (.inl (root i (channel d0 tag))) (.inr (cellAxis d0 tag,cellId tag,key T (cellAxis d0 tag) i j))
      (liftPath (cellPre T W d0 i j tag) ++
        [(.inl (gate d0 i j tag),.inr (cellAxis d0 tag,cellId tag,key T (cellAxis d0 tag) i j))]) := by
  have want := cellWant d0 tag i j
  rcases tag with ⟨e,b,c⟩|⟨b,c⟩|⟨a,b,c⟩
  · refine directRequest T d0 act _ _ _ ?_ want
    rcases nine e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      cases c <;> simp [equation,gate,plan]
  · refine directRequest T d0 act _ _ _ ?_ want
    cases b <;> cases c <;> simp [gate]
  · refine chainRequest T a act b _ _ (W.stages a j b) ?_ want (W.ok a j b) (W.sorted a j b)
    cases b <;> cases c <;> simp [channel]
#print axioms cellMotion
#print axioms localCellWinner
end BitScale.Projected.Array
