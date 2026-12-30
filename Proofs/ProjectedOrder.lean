import ProjectedWinners
namespace BitScale.Projected.Array
open KleinSwap BitScale Finset
variable {I D G H : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H)

structure Wires where
  stages : D → I → Bool → List I
  ok : ∀ a j b, ∀ u ∈ stages a j b, onLine T a j b u
  sorted : ∀ a j b, (stages a j b).Pairwise (up T)
  full : ∀ a u v, same T a u v → up T u v → v ∈ stages a u true ∧ u ∈ stages a v false

theorem enumerated [Fintype I] (inj : Function.Injective T.rank) :
    ∃ p : List I, p.Pairwise (up T) ∧ ∀ i, i ∈ p := by
  classical
  let raw : List I := (univ : Finset I).toList
  let test := fun i j => decide (T.rank i ≤ T.rank j)
  have sorted := List.pairwise_mergeSort (le:=test)
    (by intro a b c; simp [test]; omega)
    (by intro a b; simp [test]; omega) raw
  have nd := (List.mergeSort_perm raw test).nodup_iff.mpr (nodup_toList _)
  refine ⟨raw.mergeSort test,?_,fun i => List.mem_mergeSort.mpr (show i ∈ raw by simp [raw])⟩
  have pair := sorted.and (List.nodup_iff_pairwise_ne.mp nd)
  exact pair.imp (by
    intro a b g
    unfold up
    exact lt_of_le_of_ne (of_decide_eq_true g.1) (fun e => g.2 (inj e)))

theorem allWires [Fintype I] (inj : Function.Injective T.rank)
    (ext : ∀ a j b, (2:ℤ)*T.M+5 ≤ T.finalRank a j b) :
    Nonempty (Wires T) := by
  classical
  obtain ⟨p,order,all⟩ := enumerated T inj
  let L := fun a j b => p.filter (fun u => decide (onLine T a j b u))
  have mem (a j b u) : u ∈ L a j b ↔ onLine T a j b u := by simp [L,all]
  refine ⟨⟨L,fun a j b u => (mem a j b u).mp,
    fun _ _ _ => order.sublist List.filter_sublist,?_⟩⟩
  intro a u v same' up'
  have t := T.small u
  have r := T.small v
  have g := ext a u true
  have h := ext a v false
  rw [mem,mem]
  refine ⟨⟨same',up',?_⟩,⟨Eq.symm same',up',?_⟩⟩ <;> simp [ticks,e] <;> omega

open Base

theorem meetAt (W : Wires T) (a u v) (same' : same T a u v) (up' : up T u v) :
    joint a u v ∈ (W.stages a u true).map (wire a u true) ∧
    joint a u v ∈ (W.stages a v false).map (wire a v false) := by
  obtain ⟨x,y⟩ := W.full a u v same' up'
  exact ⟨List.mem_map.mpr ⟨v,x,rfl⟩,List.mem_map.mpr ⟨u,y,rfl⟩⟩
#print axioms allWires
#print axioms meetAt
end BitScale.Projected.Array
