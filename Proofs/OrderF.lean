import BlockTriParent
import RotationPhase

namespace BitScale.OrderF
open Minor Rotation
noncomputable section
variable {b p : ℕ} {G K : Type} [LinearOrder G] [LinearOrder K]

def indexer {α β : Type} [Fintype α] [LinearOrder β] {n : ℕ}
    (h : Fintype.card α = n) (f : α → β) (inj : Function.Injective f) : α ≃ Fin n :=
  letI := LinearOrder.lift' f inj
  (Fintype.orderIsoFinOfCardEq α h).symm.toEquiv
theorem indexer_lt {α β : Type} [Fintype α] [LinearOrder β] {n : ℕ}
    (h : Fintype.card α = n) (f : α → β) (inj : Function.Injective f) (x y : α) :
    indexer h f inj x < indexer h f inj y ↔ f x < f y := by
  letI := LinearOrder.lift' f inj
  exact (Fintype.orderIsoFinOfCardEq α h).symm.lt_iff_lt
def ord (g : Blocks b p → G) (key : Blocks b p → K)
    (inj : Function.Injective (fun x => (g x,key x))) : Order b p :=
  indexer (show Fintype.card (Blocks b p) = b*p by simp [Blocks,mul_comm])
    (fun x => toLex (g x,key x)) (toLex.injective.comp inj)

theorem ord_lt_iff (g : Blocks b p → G) (key : Blocks b p → K)
    (inj : Function.Injective (fun x => (g x,key x))) (x y : Blocks b p) :
    ord g key inj x < ord g key inj y ↔ g x < g y ∨ g x = g y ∧ key x < key y :=
  (indexer_lt (show Fintype.card (Blocks b p) = b*p by simp [Blocks,mul_comm]) (fun x => toLex (g x,key x)) (toLex.injective.comp inj) x y).trans Prod.Lex.lt_iff

def rank (perm : Children b p) (x : Blocks b p) := (col (perm x.2 x.1,x.2)).val
theorem rank_inj (perm : Children b p) : Function.Injective (rank perm) := by
  intro x y e
  have h : (perm x.2 x.1,x.2) = (perm y.2 y.1,y.2) := col.injective (Fin.ext e)
  exact (Equiv.prodCongrLeft perm).injective h

def contents (e : Order b p) : List (Blocks b p) := List.ofFn e.symm
theorem ranks_eq (perm : Children b p) (e : Order b p) :
    ranks (parent perm e) = (contents e).map (rank perm) := by
  rw [contents,List.map_ofFn]; rfl
theorem contents_nodup (e : Order b p) : (contents e).Nodup := List.nodup_ofFn.mpr e.symm.injective
theorem contents_all (e : Order b p) (x : Blocks b p) : x ∈ contents e :=
  List.mem_ofFn.mpr (e.symm.surjective x)
theorem contents_sorted (e : Order b p) : (contents e).Pairwise (fun x y => e x < e y) := by
  apply List.pairwise_ofFn.mpr
  intro i j h
  simp [h]

def base (g : Blocks b p → G) (r : Blocks b p → ℕ) (hr : Function.Injective r) :=
  ord g r (fun _ _ e => hr (Prod.mk.inj e).2)
def groupList (g : Blocks b p → G) (r : Blocks b p → ℕ) (hr : Function.Injective r) (k : G) :=
  (contents (base g r hr)).filter (fun x => decide (g x = k))
def flag (g : Blocks b p → G) (r : Blocks b p → ℕ) (hr : Function.Injective r)
    (v : G → Bits) (x : Blocks b p) :=
  v (g x) ((groupList g r hr (g x)).idxOf x)
def moved (g : Blocks b p → G) (r : Blocks b p → ℕ) (hr : Function.Injective r)
    (v : G → Bits) : Order b p :=
  ord g (fun x => toLex (flag g r hr v x,r x))
    (by intro x y h;exact hr (Prod.mk.inj (toLex.injective (Prod.mk.inj h).2)).2)

theorem base_lt (g : Blocks b p → G) (r : Blocks b p → ℕ) (hr : Function.Injective r)
    (x y : Blocks b p) :
    base g r hr x < base g r hr y ↔ g x < g y ∨ g x = g y ∧ r x < r y :=
  ord_lt_iff _ _ _ _ _

theorem moved_lt (g : Blocks b p → G) (r : Blocks b p → ℕ) (hr : Function.Injective r)
    (v : G → Bits) (x y : Blocks b p) :
    moved g r hr v x < moved g r hr v y ↔ g x < g y ∨ g x = g y ∧
      (flag g r hr v x < flag g r hr v y ∨
        flag g r hr v x = flag g r hr v y ∧ r x < r y) := by
  exact (ord_lt_iff g (fun x => toLex (flag g r hr v x,r x))
    (fun _ _ h => hr (Prod.mk.inj (toLex.injective (Prod.mk.inj h).2)).2) x y).trans
    (or_congr Iff.rfl (and_congr Iff.rfl Prod.Lex.lt_iff))

theorem group_mem (g : Blocks b p → G) (r : Blocks b p → ℕ) (hr : Function.Injective r)
    (k : G) (x : Blocks b p) : x ∈ groupList g r hr k ↔ g x = k := by
  simp [groupList,contents_all]
theorem group_sorted (g : Blocks b p → G) (r : Blocks b p → ℕ) (hr : Function.Injective r)
    (k : G) : ((groupList g r hr k).map r).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  have h := (contents_sorted (base g r hr)).filter (fun x => decide (g x = k))
  apply h.imp_of_mem
  intro x y hx hy he
  have a := (group_mem g r hr k x).mp hx
  have b := (group_mem g r hr k y).mp hy
  simpa [a,b] using (base_lt g r hr x y).mp he
#print axioms ord_lt_iff
#print axioms group_sorted
end
end BitScale.OrderF
