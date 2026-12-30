import FractionTag

namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale.Projected.Prices Base Channel Sampling
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]

abbrev Hub (I D G H : Type) := Global I D G H ⊕ RowTag D × H × Bool × G

def embedOld (p : Route (Global I D G H)) : Route (Hub I D G H) :=
  p.map (fun e => (.inl e.1,.inl e.2))

def inject (q : Request (Global I D G H)) : Request (Hub I D G H) :=
  ⟨.inl q.s,.inl q.t,embedOld q.path⟩

def basePrice (z : Edge (Hub I D G H) → ℤ) (e : Edge (Global I D G H)) :=
  z (.inl e.1,.inl e.2)

variable (T : ArrayData I D G H)
noncomputable def attachFee : Edge (Hub I D G H) → ℤ
  | (.inl x,.inl y) => extPrice T (x,y)
  | _ => 1

variable (W : Wires T) (d0 : D)
def rowCore (tag : RowTag D) (hidden : H) (x : G) :=
  rowRequest T W tag ((T.coords (rowAxis d0 tag)).symm (x,hidden))
def rowEntry (tag : RowTag D) (hidden : H) (x : G) :=
  (rowCore T W d0 tag hidden x).s

inductive attach : Hub I D G H → Hub I D G H → Prop
| old {x y} : ext T x y → attach (.inl x) (.inl y)
| first (tag : RowTag D) (hidden : H) (x a : G) : T.projected a →
   attach (.inl (rowCore T W d0 tag hidden x).t) (.inr (tag,hidden,false,x+a))
| second (tag : RowTag D) (hidden : H) (x a : G) : T.projected a →
   attach (.inr (tag,hidden,false,x)) (.inr (tag,hidden,true,x+a))

def rowPart (tag : RowTag D) (hidden : H) (x y : G) : Request (Hub I D G H) :=
  let r := rowCore T W d0 tag hidden x
  let v : Hub I D G H := .inr (tag,hidden,false,x+y)
  let u : Hub I D G H := .inr (tag,hidden,true,x+(y+y))
  ⟨.inl r.s,u,embedOld r.path ++ [(.inl r.t,v),(v,u)]⟩

theorem attachPos (e : ∀ x y, ext T x y → 0 < extPrice T (x,y))
    (x y) (h : attach T W d0 x y) : 0 < attachFee T (x,y) := by
  cases h with
  | old p => exact e _ _ p
  | first | second => exact one_pos

theorem attachIn {x y p} (h : Walk (ext T) x y p) :
    Walk (attach T W d0) (.inl x) (.inl y) (embedOld p) := by
  induction h with
  | nil => exact .nil _
  | step e _ ih => exact .step (.old e) ih

theorem attachOut {x y p} (h : Walk (attach T W d0) (.inr x) (.inl y) p) : False := by
  cases h with
  | step e tail =>
    cases e with
    | second =>
      cases tail with
      | step e' _ => cases e'

theorem attachBack {x y p} (h : Walk (attach T W d0) (.inl x) (.inl y) p) :
    ∃ q, Walk (ext T) x y q ∧ p = embedOld q := by
  induction p generalizing x with
  | nil => cases h;exact ⟨[],.nil _,rfl⟩
  | cons e p ih =>
    cases h with
    | step a tail =>
      cases a with
      | old g =>
        obtain ⟨q,hq,rfl⟩ := ih tail
        exact ⟨_,.step g hq,rfl⟩
      | first => exact (attachOut T W d0 tail).elim

theorem baseCost (z : Edge (Hub I D G H) → ℤ) (p : Route (Global I D G H)) :
    cost z (embedOld p) = cost (basePrice z) p := by
  simp [embedOld,cost,List.map_map,Function.comp_def,basePrice]; rfl

theorem preserveCell {q : Request (Global I D G H)}
    (h : Wins (ext T) (extPrice T) q) : Wins (attach T W d0) (attachFee T) (inject q) := by
  refine ⟨attachIn T W d0 h.1,?_⟩
  intro p hp
  obtain ⟨l,hl,rfl⟩ := attachBack T W d0 hp
  change cost (attachFee T) (embedOld q.path) ≤ _
  rw [baseCost,baseCost]
  exact h.2 _ hl

theorem pullCell {q : Request (Global I D G H)} {z}
    (h : Wins (attach T W d0) z (inject q)) : Wins (ext T) (basePrice z) q := by
  obtain ⟨r,walk,e⟩ := attachBack T W d0 h.1
  have inj : Function.Injective (fun e : Edge (Global I D G H) =>
      ((.inl e.1,.inl e.2) : Edge (Hub I D G H))) := by
    rintro ⟨x,y⟩ ⟨a,b⟩ eq;simpa using eq
  have eq : q.path = r := List.map_injective_iff.mpr inj e
  refine ⟨eq.symm ▸ walk,?_⟩
  intro p hp
  rw [←baseCost,←baseCost]
  exact h.2 _ (attachIn T W d0 hp)
#print axioms preserveCell
#print axioms pullCell
end BitScale.Projected.Array
