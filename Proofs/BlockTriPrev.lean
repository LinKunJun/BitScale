import BlockTri
import OrderF
import ShiftOcc

namespace BitScale.Minor
open OrderF Shift Rotation
noncomputable section
variable {b p : ℕ}

def beforeRow (perm : Children b p) (d : Shifts b p) (x : Blocks b p) :=
  let l := groupList (group d) (rank perm) (rank_inj perm) (group d x)
  (l.take (l.idxOf x)).getLast?

theorem beforeRow_eq (perm : Children b p) (d : Shifts b p)
    (g : Groups p) (x : Blocks b p) (h t : List (Blocks b p))
    (e : groupList (group d) (rank perm) (rank_inj perm) g = h ++ x::t) :
    beforeRow perm d x = h.getLast? := by
  have mem := (group_mem (group d) (rank perm) (rank_inj perm) g x).mp
    (by rw [e];simp)
  have nd : (groupList (group d) (rank perm) (rank_inj perm) g).Nodup :=
    (contents_nodup _).filter _
  rw [e] at nd
  have notin : x ∉ h := fun hx =>
    (List.nodup_append.mp nd).2.2 x hx x List.mem_cons_self rfl
  simp only [beforeRow,mem,e,List.idxOf_append_of_notMem notin,List.idxOf_cons_self,
    Nat.add_zero,List.take_left]

theorem beforeRow_lt (perm : Children b p) (d : Shifts b p)
    (x y : Blocks b p) (e : beforeRow perm d x = some y) : y.2 < x.2 := by
  have mem := (group_mem (group d) (rank perm) (rank_inj perm) (group d x) x).mpr rfl
  obtain ⟨h,t,eq⟩ := List.append_of_mem mem
  rw [beforeRow_eq perm d _ x _ _ eq] at e
  obtain ⟨h',rfl⟩ := List.getLast?_eq_some_iff.mp e
  have same := (group_mem (group d) (rank perm) (rank_inj perm) (group d x) y).mp
    (by rw [eq];simp)
  have sorted := group_sorted (group d) (rank perm) (rank_inj perm) (group d x)
  rw [eq,List.map_append] at sorted
  have lt : rank perm y < rank perm x := (List.pairwise_append.mp sorted).2.2
    _ (by simp) _ (by simp)
  rcases lt_trichotomy y.2 x.2 with l|l|l
  · exact l
  · obtain ⟨r,s⟩ := x
    obtain ⟨u,v⟩ := y
    change v = s at l
    subst v
    have f := congrArg Fin.val same
    simp only [group,Nat.add_right_cancel_iff] at f
    have z : u = r := Fin.ext f
    subst u
    exact (lt_irrefl _ lt).elim
  · have g : rank perm x < rank perm y :=
      colLower (x:=(perm x.2 x.1,x.2)) (y:=(perm y.2 y.1,y.2)) l
    exact (lt_asymm lt g).elim

theorem basePreserved (perm : Children b p) (d : Shifts b p) :
    Preserved (base (group d) (rank perm) (rank_inj perm)) := by
  intro j s t
  rw [base_lt]
  constructor
  · rintro (lt|⟨e,h⟩)
    · exact Nat.lt_of_add_lt_add_right lt
    · have eq := congrArg Fin.val e
      simp only [group,Nat.add_right_cancel_iff] at eq
      have u : s=t := Fin.ext eq
      subst s
      exact (lt_irrefl _ h).elim
  · intro lt
    exact .inl (Nat.add_lt_add_right lt _)

theorem movedStable {G : Type} [LinearOrder G]
    (perm : Children b p) (g : Blocks b p → G)
    (u v : G → Bits) (x : Blocks b p) (same : u (g x) = v (g x)) (z : ℂ) :
    rowBody perm (moved g (rank perm) (rank_inj perm) u) z x =
    rowBody perm (moved g (rank perm) (rank_inj perm) v) z x := by
  apply countStable
  intro y
  rw [moved_lt,moved_lt]
  by_cases h : g y = g x
  · simp only [flag,h,same]
  · simp [h]

theorem baseSelected {I : Type} [DecidableEq I] (perm : Children b p) (d : Shifts b p)
    (z : ℂ) (unit : ‖z‖ = 1) (l : Blocks b p → ℝ) (lp : ∀ i, 0 < l i)
    (o : Finset (Blocks b p) → I) (k : ℕ) :
    Occ.Selected (fun j => phase (perm j) z) k l
      (weighted (rowBody perm (base (group d) (rank perm) (rank_inj perm)) z) l (beforeRow perm d)) o :=
  weightedSelected perm _ (basePreserved perm d) z unit l lp _ (beforeRow_lt perm d) o k
#print axioms beforeRow_eq
#print axioms movedStable
#print axioms baseSelected
end
end BitScale.Minor
