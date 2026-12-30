import ProjectedRoles
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale BitScale.Projected.Prices Base Channel
variable {V : Type}

def chainEdges (s : V) (l : List V) (t : V) : Route V :=
  match l with
  | [] => [(s,t)]
  | v::vs => (s,v)::chainEdges v vs t

theorem chainAppend (s : V) (l : List V) (v : V) (r : List V) (t : V) :
    chainEdges s (l ++ v::r) t = chainEdges s l v ++ chainEdges v r t := by
  induction l generalizing s with
  | nil => rfl
  | cons u l ih => simp only [chainEdges,List.cons_append,ih]

theorem chainMem {s t : V} {x : V} {l : List V} (h : x ∈ l) :
    ∃ a b, chainEdges s l t = chainEdges s a x ++ chainEdges x b t := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  exact ⟨a,b,chainAppend _ _ _ _ _⟩
#print axioms chainMem
end BitScale.Projected.Array
