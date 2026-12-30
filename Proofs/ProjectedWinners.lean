import ProjectedList
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale BitScale.Projected.Prices Base Channel
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H)

def wire (a : D) (j : I) (b : Bool) (u : I) : Base I D :=
  if b then joint a j u else joint a u j
def wireSource (j : I) (b : Bool) : Base I D := signal j (if b then .G else .V)
def ticks (j : I) (b : Bool) (u : I) := if b then e T j u else e T u j
def onLine (a : D) (j : I) (b : Bool) (u : I) :=
  same T a j u ∧ (if b then up T j u else up T u j) ∧ ticks T j b u < T.finalRank a j b

def wirePath (a : D) (j : I) (b : Bool) (l : List I) : Route (Base I D) :=
  chainEdges (wireSource j b) (l.map (wire a j b)) (final a j b)

theorem following (a : D) (j : I) (b : Bool) (u : I) (l : List I)
    (ok : ∀ m ∈ u::l, onLine T a j b m) (order : (u::l).Pairwise (up T)) :
    let p := chainEdges (wire a j b u) (l.map (wire a j b)) (final a j b)
    Walk (BaseArc T) (wire a j b u) (final a j b) p ∧
    cost (fee T) p = T.finalRank a j b - ticks T j b u := by
  induction l generalizing u with
  | nil =>
    obtain ⟨_,g,h⟩ := ok u (by simp)
    cases b
    · exact ⟨.step (.doneV a u j h) (.nil _),by simp [chainEdges,wire,cost,fee,ticks]⟩
    · exact ⟨.step (.doneG a j u g h) (.nil _),by simp [chainEdges,wire,cost,fee,ticks]⟩
  | cons v l ih =>
    obtain ⟨h,o⟩ := List.pairwise_cons.mp order
    obtain ⟨walk,price⟩ := ih v (fun x hx => ok _ (List.mem_cons_of_mem _ hx)) o
    have rel : BaseArc T (wire a j b u) (wire a j b v) := by
      have e := (ok v (by simp)).1
      cases b
      · exact .nextV a u j v (Eq.symm e) (h v (by simp))
      · exact .nextG a j u v e (h v (by simp))
    refine ⟨.step rel walk,?_⟩
    have val : fee T (wire a j b u,wire a j b v) =
        ticks T j b v - ticks T j b u := by cases b <;> rfl
    change fee T (wire a j b u,wire a j b v) +
      cost (fee T) (chainEdges (wire a j b v) (l.map (wire a j b)) (final a j b)) = _
    rw [val,price]
    ring

theorem wireTight (a : D) (j : I) (b : Bool) (l : List I)
    (ok : ∀ m ∈ l, onLine T a j b m) (order : l.Pairwise (up T)) :
    Walk (BaseArc T) (wireSource j b) (final a j b) (wirePath a j b l) ∧
    cost (fee T) (wirePath a j b l) = T.finalRank a j b := by
  cases l with
  | nil =>
    cases b
    · exact ⟨.step (.emptyV _ _) (.nil _),by simp [wirePath,wireSource,chainEdges,cost,fee]⟩
    · exact ⟨.step (.emptyG _ _) (.nil _),by simp [wirePath,wireSource,chainEdges,cost,fee]⟩
  | cons v l =>
    obtain ⟨walk,price⟩ := following T a j b v l ok order
    have rel : BaseArc T (wireSource j b) (wire a j b v) := by
      obtain ⟨e,h,_⟩ := ok v (by simp)
      cases b
      · exact .firstV a v j (Eq.symm e) h
      · exact .firstG a j v e h
    refine ⟨.step rel walk,?_⟩
    have val : fee T (wireSource j b,wire a j b v) = ticks T j b v := by cases b <;> rfl
    change fee T (wireSource j b,wire a j b v) +
      cost (fee T) (chainEdges (wire a j b v) (l.map (wire a j b)) (final a j b)) = _
    rw [val,price];ring

def feed (i j : I) (b : Bool) (r : Channel) : Route (Base I D) :=
  match b,r with
  | true,B => [(root i B,privateV i .z),(privateV i .z, signal j .G)]
  | _,_ => [(root i r,wireSource j b)]

theorem feedPrices (a : D) {i j : I} (act : active T i j) (b : Bool) (r : Channel)
    (chosen : r=A ∨ r=(if b then B else C)) :
    Walk (BaseArc T) (root i r) (wireSource j b) (feed i j b r) ∧
    cost (fee T) (feed i j b r) + T.finalRank a j b = potential T i r (final a j b) := by
  have even : k T = 2 * 2^(T.M^2+7) := (levels (T.small i) (T.small i)).2.2.2.2
  cases b <;> rcases chosen with rfl|rfl
  all_goals constructor
  all_goals first
    | exact .step (.direct _ _ _ _ act) (.nil _)
    | exact .step (.personal i B .z (by simp)) (.step (.detour _ _ act) (.nil _))
    | simp [feed,wireSource,cost,fee,potential,lookup,signalPrice,privatePrice,row,cell,BitScale.entry] <;> omega

theorem chainRequest (a : D) {i j : I} (act : active T i j) (b : Bool) (r : Channel)
    (u : Role) (l : List I)
    (chosen : r=A ∨ r=(if b then B else C))
    (req : Requested (plan a i j u) r (final a j b))
    (ok : ∀ m ∈ l, onLine T a j b m) (order : l.Pairwise (up T)) :
    Optimal (Aug T (scheme T)) (charge T (scheme T))
      (.inl (root i r)) (.inr (a,u,key T a i j))
      (liftPath (feed i j b r ++ wirePath a j b l) ++
        [(.inl (final a j b),.inr (a,u,key T a i j))]) := by
  obtain ⟨w,h⟩ := wireTight T a j b l ok order
  obtain ⟨f,g⟩ := feedPrices T a act b r chosen
  exact realRequests T a u act r (f.join w) (by rw [cost_join,h,g]) req

theorem directRequest (a : D) {i j : I} (act : active T i j) (r : Channel) (u : Role)
    (d : Base I D) (choices : (∃ m, d = signal j m) ∨ (∃ m, d = privateV i m ∧ m ≠ .z))
    (req : Requested (plan a i j u) r d) :
    Optimal (Aug T (scheme T)) (charge T (scheme T))
      (.inl (root i r)) (.inr (a,u,key T a i j))
      (liftPath [(root i r,d)] ++ [(.inl d,.inr (a,u,key T a i j))]) := by
  have arc : BaseArc T (root i r) d := by
    rcases choices with ⟨m,rfl⟩|⟨m,rfl,g⟩
    · exact .direct _ _ _ _ act
    · exact .personal _ _ _ (fun z => (g z).elim)
  exact realRequests T a u act r (.step arc (.nil _)) (by simp [cost,fee]) req

#print axioms wireTight
#print axioms chainRequest
#print axioms directRequest
end BitScale.Projected.Array
