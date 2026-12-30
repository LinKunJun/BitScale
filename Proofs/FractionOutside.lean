import FractionOuter
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale.Projected.Prices Base Channel More
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H)

def mode : Global I D G H → Bool × Channel
  | .inl (.inl (.root _ r)) => (false,r)
  | .inr (.outer _ _ r) => (true,r)
  | _ => (false,A)

def portal (q : Bool) (i : I) : Priv → Entry
  | .r => if q then BitScale.entry (k T) (high T i) (high T i) else privatePrice T i .r
  | p => privatePrice T i p

def epot (q : Bool × Channel) : Global I D G H → ℤ
  | .inl (.inl (.privateV i m)) => lookup q.2 (portal T q.1 i m)
  | .inr (.ref _ _ z) => if z then k T / 2 else k T
  | .inr (.meet a u v) => if q.1 then lookup q.2
      (BitScale.entry (k T + e T u v) (high T u) (l T v)) else 0
  | .inr (.last a j b) => if q.1 then lookup q.2 (if b then
      ⟨k T,k T-high T j,0⟩ else ⟨k T,0,k T-l T j⟩) + T.finalRank a j b else 0
  | _ => 0

def settle (id : EqID I D) (x : Global I D G H) :=
  3*k T - epot T (mode (four T id).u) x

noncomputable def extPrice : Edge (Global I D G H) → ℤ
  | (.inl x,.inl y) => charge T (scheme T) (x,y)
  | (.inr (.outer _ _ r),v) => epot T (true,r) v
  | (.inr (.ref _ _ true), .inl (.inl (.privateV i .r))) => k T/2 - high T i
  | (x,.inr (.sink id)) => settle T id x
  | (.inl (.inl (.privateV _ .l)),.inr (.meet _ u v)) => e T u v - 1
  | (.inl (.inl (.privateV _ .r)),.inr (.meet _ u v)) => e T u v
  | (.inl (.inl (.privateV _ .l)),.inr (.last a j b)) => T.finalRank a j b - 1
  | (.inl (.inl (.privateV _ .r)),.inr (.last a j b)) => T.finalRank a j b
  | (.inr (.meet _ u v),.inr (.meet _ y z)) => e T y z - e T u v
  | (.inr (.meet _ u v),.inr (.last a j b)) => T.finalRank a j b - e T u v
  | _ => 1

theorem insidePrice (p : Route (Site I D G H Role)) :
    cost (extPrice T) (into p) = cost (charge T (scheme T)) p := by
  simp [cost,into,List.map_map,Function.comp_def,extPrice]

theorem preserveOptimal {x y p}
    (h : Optimal (Aug T (scheme T)) (charge T (scheme T)) x y p) :
    Optimal (ext T) (extPrice T) (.inl x) (.inl y) (into p) := by
  refine ⟨preserveWalk T h.1,?_⟩
  intro q walk
  obtain ⟨r,w,rfl⟩ := pullback T walk
  rw [insidePrice,insidePrice]
  exact h.2 r w

theorem innerWinner {w : Edge (Global I D G H) → ℤ} {x y p}
    (h : Optimal (ext T) w (.inl x) (.inl y) (into p)) :
    Optimal (Aug T (scheme T)) (fun e => w (.inl e.1,.inl e.2)) x y p := by
  have eq (q : Route (Site I D G H Role)) :
      cost (fun e => w (.inl e.1,.inl e.2)) q = cost w (into q) := by
    simp [cost,into,List.map_map,Function.comp_def]
  obtain ⟨q,wq,e⟩ := pullback T h.1
  let g := fun z : Edge (Site I D G H Role) =>
    ((Sum.inl z.1,Sum.inl z.2) : Edge (Global I D G H))
  have inj : Function.Injective g := by rintro ⟨x,y⟩ ⟨u,v⟩ he;simpa [g] using he
  have same : p = q := List.map_injective_iff.mpr inj e
  refine ⟨same.symm ▸ wq,?_⟩
  intro r wr
  rw [eq,eq]
  exact h.2 _ (preserveWalk T wr)
#print axioms preserveOptimal
#print axioms innerWinner
end BitScale.Projected.Array
