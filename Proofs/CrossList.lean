import DigitsRequest
import FractionWalk

namespace BitScale.Digits
open KleinSwap Fraction Finset
variable {V α : Type} {G : V → V → Prop} {w : Edge V → ℤ}

def LineBlocks (G : V → V → Prop) (X : Finset (α × α)) (g v : α → V)
    (gline vline : α → Route V) :=
  ∀ x y, (x,y) ∈ X → ∃ t u z p q suffix extra, Walk G (g x) t p ∧
    Walk G (v y) t q ∧ Walk G t u suffix ∧ Walk G t z extra ∧
    gline x = p ++ suffix ∧ vline y = q ++ extra

theorem coreCross {r : Roots V} {g v z x : V} {p q : Route V}
    (gp : Walk G g x p) (vq : Walk G v x q)
    {t₁ t₂ t₃ t₄ : V} {b₁ b₂ b₃ b₄ : Route V}
    (a : Optimal G w r.A t₁ ((r.A,g)::(p ++ b₁)))
    (b : Optimal G w r.B t₂ ((r.B,z)::(z,g)::(p ++ b₂)))
    (c : Optimal G w r.A t₃ ((r.A,v)::(q ++ b₃)))
    (d : Optimal G w r.C t₄ ((r.C,v)::(q ++ b₄))) :
    crossRequests G w r g v z := by
  have zg : G z g := by
    have path := b.1
    cases path with
    | step _ tail => cases tail with | step edge _ => exact edge
  exact ⟨x,p,q,(z,g)::p,⟨gp,[(r.A,g)],b₁,t₁,a⟩,⟨gp,[(r.B,z),(z,g)],b₂,t₂,b⟩,
    ⟨vq,[(r.A,v)],b₃,t₃,c⟩,⟨vq,[(r.C,v)],b₄,t₄,d⟩,⟨.step zg gp,[(r.B,z)],b₂,t₂,b⟩⟩

theorem crossLinesSuffix {r : Roots V} {g v : α → V} {z : V} {X : Finset (α × α)}
    {gline vline : α → Route V} (lines : LineBlocks G X g v gline vline)
    {x y : α} (mem : (x,y) ∈ X)
    {t₁ t₂ t₃ t₄ : V} {b₁ b₂ b₃ b₄ : Route V}
    (a : Optimal G w r.A t₁ ((r.A,g x)::(gline x ++ b₁)))
    (b : Optimal G w r.B t₂ ((r.B,z)::(z,g x)::(gline x ++ b₂)))
    (c : Optimal G w r.A t₃ ((r.A,v y)::(vline y ++ b₃)))
    (d : Optimal G w r.C t₄ ((r.C,v y)::(vline y ++ b₄))) :
    crossRequests G w r (g x) (v y) z := by
  obtain ⟨t,u,s,p,q,L,M,hp,hq,_,_,eg,ev⟩ := lines x y mem
  rw [eg,List.append_assoc] at a b
  rw [ev,List.append_assoc] at c d
  exact coreCross hp hq a b c d

def links (s : V) (t : V) : List V → Route V
  | [] => [(s,t)]
  | u::l => (s,u)::links u t l

theorem splitLinks {s t : V} {l : List V} (path : Walk G s t (links s t l))
    {x : V} (m : x ∈ l) :
    ∃ p q, Walk G s x p ∧ Walk G x t q ∧ links s t l = p ++ q := by
  induction l generalizing s with
  | nil => contradiction
  | cons a l ih =>
    rw [links] at path ⊢
    cases path with
    | step e tail =>
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨[(s,x)],_,.step e (.nil _),tail,rfl⟩
      · obtain ⟨p,q,hp,hq,eq⟩ := ih tail m
        exact ⟨_,q,.step e hp,hq,by rw [eq];rfl⟩

variable [LinearOrder α]
def row (X : Finset (α × α)) (x : α) :=
  ((X.filter (fun c => c.1 = x)).image Prod.snd).sort (· ≤ ·)
def column (X : Finset (α × α)) (y : α) :=
  ((X.filter (fun c => c.2 = y)).image Prod.fst).sort (· ≤ ·)

theorem rowMem (X : Finset (α × α)) (x y : α) : y ∈ row X x ↔ (x,y) ∈ X := by
  simp [row]
theorem columnMem (X : Finset (α × α)) (x y : α) : x ∈ column X y ↔ (x,y) ∈ X := by
  simp [column]
theorem rowSorted (X : Finset (α × α)) (x : α) : (row X x).SortedLT :=
  Finset.sortedLT_sort _
theorem colSorted (X : Finset (α × α)) (y : α) : (column X y).SortedLT :=
  Finset.sortedLT_sort _

def gPath (X : Finset (α × α)) (cross : α → α → V) (g t : α → V) (x : α) :=
  links (g x) (t x) ((row X x).map (cross x))
def vPath (X : Finset (α × α)) (cross : α → α → V) (v t : α → V) (y : α) :=
  links (v y) (t y) ((column X y).map (fun x => cross x y))

theorem orderedLines (X : Finset (α × α)) (cross : α → α → V) (g v a b : α → V)
    (rows : ∀ x, Walk G (g x) (a x) (gPath X cross g a x))
    (cols : ∀ y, Walk G (v y) (b y) (vPath X cross v b y)) :
    LineBlocks G X g v (gPath X cross g a) (vPath X cross v b) := by
  intro x y m
  obtain ⟨p,r,hp,hr,e⟩ := splitLinks (rows x) (List.mem_map.mpr ⟨y,(rowMem X x y).mpr m,rfl⟩)
  obtain ⟨q,s,hq,hs,f⟩ := splitLinks (cols y) (List.mem_map.mpr ⟨x,(columnMem X x y).mpr m,rfl⟩)
  exact ⟨cross x y,a x,b y,p,q,r,s,hp,hq,hr,hs,e,f⟩
#print axioms crossLinesSuffix
#print axioms orderedLines
end BitScale.Digits

namespace BitScale.Digits
open KleinSwap Fraction Finset
variable {U α : Type} {G : U → U → Prop} {w : Edge U → ℤ}

theorem crossLines {g v z : U} {r : Roots U} {L R : Lines U}
    (meet : Incides G L R g v)
    (hg : Optimal G w r.A L.gEnd ((r.A,g)::L.gLine))
    (hb : Optimal G w r.B L.gEnd ((r.B,z)::(z,g)::L.gLine))
    (hv : Optimal G w r.A R.vEnd ((r.A,v)::R.vLine))
    (hc : Optimal G w r.C R.vEnd ((r.C,v)::R.vLine)) :
    crossRequests G w r g v z := by
  obtain ⟨t,p,q,a,b,gx,vx,_,_,e,f⟩ := meet
  rw [e] at hg hb
  rw [f] at hv hc
  exact coreCross gx vx hg hb hv hc

variable [LinearOrder α]
def chainLines (X : Finset (α × α)) (cross : α → α → U) (g v a b : α → U) (x : α) :
    Lines U := ⟨gPath X cross g a x, vPath X cross v b x,a x,b x⟩

theorem chainIncides (X : Finset (α × α)) (cross : α → α → U) (g v a b : α → U)
    (x y : α) (mem : (x,y) ∈ X)
    (gr : Walk G (g x) (a x) (gPath X cross g a x))
    (vr : Walk G (v y) (b y) (vPath X cross v b y)) :
    Incides G (chainLines X cross g v a b x) (chainLines X cross g v a b y) (g x) (v y) := by
  obtain ⟨p,r,hp,hr,e⟩ := splitLinks gr (List.mem_map.mpr ⟨y,(rowMem X x y).mpr mem,rfl⟩)
  obtain ⟨q,s,hq,hs,f⟩ := splitLinks vr (List.mem_map.mpr ⟨x,(columnMem X x y).mpr mem,rfl⟩)
  exact ⟨cross x y,p,q,r,s,hp,hq,hr,hs,e,f⟩

#print axioms crossLines
#print axioms chainIncides
end BitScale.Digits
