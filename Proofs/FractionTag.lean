import FractionOutside
import ProjectedOrder
import SamplingGlobal
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale.Projected.Prices Base Channel Sampling
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]

abbrev RowTag (D : Type) := Bool ⊕ (Bool × Bool) ⊕ (D × ((Fin 6 × Bool × Bool) ⊕ (Bool × Bool)))
def rowAxis (d0 : D) : RowTag D → D
  | .inl _ => d0
  | .inr (.inl _) => d0
  | .inr (.inr (a,_)) => a
def outWire (a : D) (j : I) (b : Bool) (u : I) : Global I D G H :=
  if b then meet a j u else meet a u j
def outSource (j : I) (b : Bool) : Global I D G H := pv j (if b then .r else .l)

variable (T : ArrayData I D G H)
def outPath (a : D) (j : I) (b : Bool) (l : List I) : Route (Global I D G H) :=
  chainEdges (outSource j b) (l.map (outWire a j b)) (finish a j b)
def outFeed (a : D) (i : I) (b : Bool) (r : Channel) : Route (Global I D G H) :=
  match b,r with
  | true,B => [(extRoot a (pr T a i) B,ref a (pr T a i) true),(ref a (pr T a i) true,pv i .r)]
  | _,_ => [(extRoot a (pr T a i) r,outSource i b)]

def eqRequest (q : EqID I D) (i j : Bool) : Request (Global I D G H) :=
  let s := Fraction.choose i (four T q).u (four T q).v
  let m := Fraction.choose j (four T q).x (four T q).y
  ⟨s,shut q,Two s m (shut q)⟩

def pick (b i : Bool) : Channel := if i then (if b then B else C) else A

def rowRequest (W : Wires T) : RowTag D → I → Request (Global I D G H)
  | .inl false, i => ⟨orig i A,pv i .l,Two (orig i A) (pv i .o) (pv i .l)⟩
  | .inl true, i => ⟨orig i C,pv i .o,Two (orig i C) (pv i .l) (pv i .o)⟩
  | .inr (.inl (u,v)), i => eqRequest T (.local0 i) u v
  | .inr (.inr (a,.inl (j,u,v))), i => eqRequest T (.link a i j) u v
  | .inr (.inr (a,.inr (b,u))), i =>
    ⟨extRoot a (pr T a i) (pick b u),finish a i b,
      outFeed T a i b (pick b u) ++ outPath a i b (W.stages a i b)⟩

def passed (W : Wires T) (w : Edge (Global I D G H) → ℤ) (i : I) :=
  ∀ tag, Wins (ext T) w (rowRequest T W tag i)

theorem rowsHit {W : Wires T} {w : Edge (Global I D G H) → ℤ} {i}
    (h : passed T W w i) :
    Fraction.rowRequests (ext T) w (inRoots i) (rowNodes i) := by
  refine ⟨h (.inl false),h (.inl true),⟨shut (.local0 i),h (.inr (.inl (false,false))),
    h (.inr (.inl (false,true))),h (.inr (.inl (true,false))),h (.inr (.inl (true,true)))⟩,?_⟩
  intro v hv
  rcases hv with rfl|rfl <;>
    exact ⟨.old (.old _ _ (.personal _ _ _ (by simp))),by simp [inRoots,rowNodes,orig,pv],
      .old (.old _ _ (.personal _ _ _ (by simp))),by simp [inRoots,rowNodes,orig,pv]⟩

theorem rowsSync {W : Wires T} {w : Edge (Global I D G H) → ℤ} {i}
    (h : passed T W w i) (a : D) :
    Fraction.syncRequests (ext T) w (inRoots i) (outRoots T a i) (rowNodes i)
      (ref a (pr T a i) true) (ref a (pr T a i) false) := by
  have eqs (j : Fin 6) :
      let q := four T (.link a i j)
      Fraction.equalSink (ext T) w q.u q.v q.x q.y :=
    ⟨shut (.link a i j), h (.inr (.inr (a,.inl (j,false,false)))),
       h (.inr (.inr (a,.inl (j,false,true)))),h (.inr (.inr (a,.inl (j,true,false)))),
       h (.inr (.inr (a,.inl (j,true,true))))⟩
  exact ⟨eqs 0,eqs 1,eqs 2,eqs 3,eqs 4,eqs 5⟩
#print axioms rowsHit
#print axioms rowsSync
end BitScale.Projected.Array
