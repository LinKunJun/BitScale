import ProjectedList
import FractionCodec
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale.Projected.Prices Base Channel
inductive EqID (I D : Type)
  | local0 (i : I)
  | link (a : D) (i : I) (j : Fin 6)

inductive More (I D G : Type)
  | outer (a : D) (g : G) (r : Channel)
  | ref (a : D) (g : G) (z : Bool)
  | meet (a : D) (u v : I)
  | last (a : D) (v : I) (b : Bool)
  | sink (id : EqID I D)

abbrev Global (I D G H : Type) := Site I D G H Role ⊕ More I D G
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
def pv (i : I) (z : Priv) : Global I D G H := .inl (.inl (.privateV i z))
def orig (i : I) (r : Channel) : Global I D G H := .inl (.inl (.root i r))
def extRoot (a : D) (g : G) (r : Channel) : Global I D G H := .inr (.outer a g r)
def ref (a : D) (g : G) (z : Bool) : Global I D G H := .inr (.ref a g z)
def meet (a : D) (u v : I) : Global I D G H := .inr (.meet a u v)
def finish (a : D) (i : I) (b : Bool) : Global I D G H := .inr (.last a i b)
def shut (id : EqID I D) : Global I D G H := .inr (.sink id)
def touches (a : D) (u v : I) := u=v
variable (T : ArrayData I D G H)

def inRoots (i : I) : Fraction.Roots (Global I D G H) :=
  ⟨orig i A,orig i B,orig i C⟩
def rowNodes (i : I) : Fraction.RowNodes (Global I D G H) :=
  ⟨pv i .o,pv i .l,pv i .r,pv i .z⟩
def outRoots (a : D) (i : I) : Fraction.Roots (Global I D G H) :=
  ⟨extRoot a (pr T a i) A,extRoot a (pr T a i) B,extRoot a (pr T a i) C⟩

def four : EqID I D → Fraction.Four (Global I D G H)
  | .local0 i => ⟨orig i B,orig i C,pv i .z,pv i .o⟩
  | .link a i j => Fraction.rowFour (inRoots i) (outRoots T a i) (rowNodes i)
      (ref a (pr T a i) true) (ref a (pr T a i) false) j.succ

inductive extra : Global I D G H → Global I D G H → Prop
  | start (a i r u) : u ≠ Priv.z → extra (extRoot a (pr T a i) r) (pv i u)
  | enter (a g r z) : (z = true → r ≠ A) → extra (extRoot a g r) (ref a g z)
  | detour (a i) : extra (ref a (pr T a i) true) (pv i .r)
  | firstG (a u v) : same T a u v → up T u v → extra (pv u .r) (meet a u v)
  | firstV (a u v) : same T a u v → up T u v → extra (pv v .l) (meet a u v)
  | nextG (a u v z) : same T a u z → up T v z → extra (meet a u v) (meet a u z)
  | nextV (a u v z) : same T a z v → up T u z → extra (meet a u v) (meet a z v)
  | doneG (a u v) : up T u v → e T u v < T.finalRank a u true → extra (meet a u v) (finish a u true)
  | doneV (a u v) : e T u v < T.finalRank a v false → extra (meet a u v) (finish a v false)
  | emptyG (a u) : extra (pv u .r) (finish a u true)
  | emptyV (a v) : 1 < T.finalRank a v false → extra (pv v .l) (finish a v false)
  | left (id) : extra (four T id).x (shut id)
  | right (id) : extra (four T id).y (shut id)

inductive ext : Global I D G H → Global I D G H → Prop
  | old {x y} : Aug T (scheme T) x y → ext (.inl x) (.inl y)
  | new {x y} : extra T x y → ext x y

def stops : Global I D G H → Prop
  | .inr (.meet ..) => True
  | .inr (.last ..) => True
  | .inr (.sink ..) => True
  | _ => False

theorem closed {x y} (a : ext T x y) (h : stops x) : stops y := by
  cases a with
  | old => contradiction
  | new g =>
    cases g with
    | start | enter | detour => contradiction
    | _ => trivial

theorem stuck {x y p} (path : Walk (ext T) x y p) (h : stops x) : stops y := by
  induction path with
  | nil => exact h
  | step g _ ih => exact ih (closed T g h)

def into (p : Route (Site I D G H Role)) : Route (Global I D G H) :=
  p.map (fun e => (.inl e.1,.inl e.2))

theorem preserveWalk {x y p} (path : Walk (Aug T (scheme T)) x y p) :
    Walk (ext T) (.inl x) (.inl y) (into p) := by
  induction path with
  | nil => exact .nil _
  | step e _ ih => exact .step (.old e) ih

theorem leaving {x y} (a : extra T (.inl x) y) : stops y := by
  generalize eq : Sum.inl x = z at a
  cases a <;> first | trivial | contradiction | cases eq

theorem pullback {x y p} (path : Walk (ext T) (.inl x) (.inl y) p) :
    ∃ q, Walk (Aug T (scheme T)) x y q ∧ p = into q := by
  induction p generalizing x with
  | nil => cases path; exact ⟨[],.nil _,rfl⟩
  | cons e p ih =>
    cases path with
    | step edge tail =>
      cases edge with
      | old a =>
        obtain ⟨q,h,rfl⟩ := ih tail
        exact ⟨_,.step a h,rfl⟩
      | new a => exact False.elim (stuck T tail (leaving T a))

#print axioms pullback
end BitScale.Projected.Array
