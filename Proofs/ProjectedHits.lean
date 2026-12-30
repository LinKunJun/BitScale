import ProjectedInside
import FractionOutside
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale BitScale.Projected.Prices Base Channel Sampling Fraction
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H) (W : Wires T) (d0 : D)

theorem cellWin (tag : CellTag D) {i j : I} (act : active T i j) :
    Wins (ext T) (extPrice T) (cellRequest T W d0 tag i j) :=
  preserveOptimal T (localCellWinner T W d0 tag act)

theorem cellEnterInj (tag : CellTag D) (h : H) : Function.Injective (cellEnter T d0 tag h) := by
  intro x y eq
  have a := (Base.root.inj (Sum.inl.inj (Sum.inl.inj eq))).1
  exact (Prod.mk.inj ((T.coords _).symm.injective a)).1
theorem cellExitInj (tag : CellTag D) (h s : H) : Function.Injective (cellExit T d0 tag h s) := by
  intro x y eq;simpa [cellExit] using eq

def column (j : I) (s : Signal) : Global I D G H := .inl (.inl (.signal j s))
def cellNodes (j : I) : ColNodes (Global I D G H) :=
  ⟨column j .O,column j .V,column j .E,column j .F,column j .G⟩

theorem cellComplete {i j : I} {w : Edge (Global I D G H) → ℤ}
    (all : ∀ tag, Wins (ext T) w (cellRequest T W d0 tag i j)) :
    cellRequests (ext T) w (inRoots i) (rowNodes i) (cellNodes j) := by
  let stop := fun u => (Sum.inl (Sum.inr (d0,u,key T d0 i j)) : Global I D G H)
  have h := fun e b c => all (.inl (e,b,c))
  have g := fun b c => all (.inr (.inl (b,c)))
  refine ⟨⟨stop .VO,h 0 false false,h 0 false true,h 0 true false,h 0 true true⟩,
    ⟨stop .EV,h 1 false false,h 1 false true,h 1 true false,h 1 true true⟩,
    ⟨stop .EO,h 2 false false,h 2 false true,h 2 true false,h 2 true true⟩,
    ⟨stop .FE,h 3 false false,h 3 false true,h 3 true false,h 3 true true⟩,
    ⟨stop .FV,h 4 false false,h 4 false true,h 4 true false,h 4 true true⟩,
    ⟨stop .GF,h 5 false false,h 5 false true,h 5 true false,h 5 true true⟩,
    ⟨stop .GO,h 6 false false,h 6 false true,h 6 true false,h 6 true true⟩,
    ⟨stop .Xo,h 7 false false,h 7 false true,h 7 true false,h 7 true true⟩,
    ⟨stop .Yo,h 8 false false,h 8 false true,h 8 true false,h 8 true true⟩,
    ⟨stop .low,g false false,g false true⟩,⟨stop .high,g true false,g true true⟩⟩

def liftNode (x : Base I D) : Global I D G H := .inl (.inl x)
def mapped (p : Route (Base I D)) : Route (Global I D G H) :=
  into (liftPath p)
theorem mappedJoin (p q : Route (Base I D)) :
    mapped (G:=G) (H:=H) (p++q) = mapped p ++ mapped q := by simp [mapped,liftPath,into]
theorem mappedWalk {u v p} (h : Walk (BaseArc T) u v p) :
    Walk (ext T) (liftNode u) (liftNode v) (mapped p) :=
  preserveWalk T (liftWalk T (scheme T) h)

theorem endsAt (s : Base I D) (l : List (Base I D)) (y t : Base I D) (q : Route (Base I D))
    (w : Walk (BaseArc T) s t (chainEdges s l y ++ q)) :
    Walk (BaseArc T) s y (chainEdges s l y) := by
  induction l generalizing s with
  | nil =>
    cases w with
    | step e _ => exact .step e (.nil _)
  | cons x l ih =>
    cases w with
    | step e tail => exact .step e (ih x tail)

theorem chainHit {i j : I} {w : Edge (Global I D G H) → ℤ} (a : D) (b c : Bool)
    (win : Wins (ext T) w (cellRequest T W d0 (.inr (.inr (a,b,c))) i j))
    {p q : Route (Base I D)} (split : wirePath a j b (W.stages a j b) = p ++ q)
    {v : Base I D} (wp : Walk (BaseArc T) (wireSource j b) v p) :
    let r := channel d0 (.inr (.inr (a,b,c)))
    ∃ t tail, Optimal (ext T) w (orig i r) t
      (mapped (feed i j b r) ++ mapped p ++ tail) := by
  let id := chainId b c
  let endpt := (a,id,key T a i j)
  let r := channel d0 (.inr (.inr (a,b,c)))
  refine ⟨.inl (.inr endpt),mapped q ++ into [(.inl (final a j b),.inr endpt)],?_⟩
  change Optimal (ext T) w (orig i r) (.inl (.inr endpt))
    (into (liftPath (feed i j b r ++ wirePath a j b (W.stages a j b)) ++
      [(.inl (final a j b),.inr endpt)])) at win
  rw [split] at win
  simpa only [mapped,into,liftPath,List.map_append,List.append_assoc] using win

theorem chainStart (a : D) (j : I) (b : Bool) {v} (mem : v ∈ (W.stages a j b).map (wire a j b)) :
    ∃ p q, wirePath a j b (W.stages a j b) = p ++ q ∧
      Walk (BaseArc T) (wireSource j b) v p := by
  obtain ⟨a',b',eq⟩ := chainMem (s:=wireSource j b) (t:=final a j b) mem
  have w := (wireTight T a j b (W.stages a j b) (W.ok a j b) (W.sorted a j b)).1
  unfold wirePath at w
  rw [eq] at w
  exact ⟨_,_,eq,endsAt T _ _ _ _ _ w⟩

theorem cellCross {i j k : I} {w : Edge (Global I D G H) → ℤ}
    (act : active T i j)
    (one : ∀ tag, Wins (ext T) w (cellRequest T W d0 tag i j))
    (two : ∀ tag, Wins (ext T) w (cellRequest T W d0 tag i k))
    (a : D) (line : same T a j k) (lt : up T j k) :
    crossRequests (ext T) w (inRoots i) (cellNodes j).g (cellNodes k).v (rowNodes i).z := by
  obtain ⟨u,v⟩ := meetAt T W a j k line lt
  obtain ⟨p,r,pr,pw⟩ := chainStart T W a j true u
  obtain ⟨q,s,qs,qw⟩ := chainStart T W a k false v
  obtain ⟨x,tx,ax⟩ := chainHit T W d0 a true false (one _) pr pw
  obtain ⟨y,ty,by'⟩ := chainHit T W d0 a true true (one _) pr pw
  obtain ⟨z,tz,az⟩ := chainHit T W d0 a false false (two _) qs qw
  obtain ⟨t,tt,ct⟩ := chainHit T W d0 a false true (two _) qs qw
  have pp := mappedWalk T pw
  have qq := mappedWalk T qw
  let e : Edge (Global I D G H) := (pv i .z,column j .G)
  have ez : ext T e.1 e.2 := .old (.old _ _ (.detour _ _ act))
  refine ⟨liftNode (joint a j k),mapped p,mapped q,e::mapped p,
    ⟨pp,_,tx,x,ax⟩,⟨pp,_,ty,y,by'⟩,⟨qq,_,tz,z,az⟩,⟨qq,_,tt,t,ct⟩,
    ⟨.step ez pp,[(orig i B,pv i .z)],ty,y,by'⟩⟩

#print axioms cellWin
#print axioms cellComplete
#print axioms cellCross
end BitScale.Projected.Array
