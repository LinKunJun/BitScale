import Shift
import BlockTriDefs
import Occ
namespace BitScale.Shift
open Minor Finset
variable {b p k : ℕ}
abbrev Groups (p : ℕ) := Fin (2*p+1)
abbrev Signature (b p : ℕ) := Groups p → Fin (p*b+1)
def group (d : Shifts b p) (x : Blocks b p) : Groups p :=
  ⟨x.1.val+(d x.2).val,by omega⟩
def occ (d : Shifts b p) (s : Finset (Blocks b p)) (g : Groups p) : Fin (p*b+1) :=
  ⟨(s.filter fun x => group d x = g).card, Nat.lt_succ_of_le
    (by simpa [Blocks] using card_le_univ (s.filter fun x => group d x = g))⟩
def a (i : Signature b p) (g : Groups p) := (i g).val
end BitScale.Shift
namespace BitScale.Shift
open Minor Finset
variable {b p k : ℕ}
theorem conflict_iff (t : Table b p k) (d : Shifts b p) (x : Blocks b p)
    (hx : x ∈ rows t) :
    (∃ l ∈ others x.2, ∃ u ∈ (t l).1.val, x.1.val+(d x.2).val = u.val+(d l).val) ↔
      2 ≤ a (occ d (rows t)) (group d x) := by
  let s := (rows t).filter fun y => group d y = group d x
  have mx : x ∈ s := mem_filter.mpr ⟨hx,rfl⟩
  change _ ↔ 1 < s.card
  rw [one_lt_card]
  constructor
  · rintro ⟨l,hl,u,hu,h⟩
    refine ⟨(u,l),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,Fin.ext h.symm⟩,x,mx,?_⟩
    exact fun e => (mem_erase.mp hl).1 (congrArg Prod.snd e)
  · rintro ⟨y,hy,z,hz,ne⟩
    have alt : ∃ v ∈ s, v ≠ x := by
      by_cases e : y = x
      · exact ⟨z,hz,e ▸ Ne.symm ne⟩
      · exact ⟨y,hy,e⟩
    obtain ⟨⟨u,l⟩,m,h⟩ := alt
    obtain ⟨r,g⟩ := mem_filter.mp m
    have eq : x.1.val+(d x.2).val = u.val+(d l).val := (congrArg Fin.val g).symm
    refine ⟨l,mem_erase.mpr ⟨?_,mem_univ _⟩,u,(mem_filter.mp r).2,eq⟩
    intro e
    rw [e] at eq
    exact h (Prod.ext (Fin.ext (Nat.add_right_cancel eq).symm) e)

theorem collision_eq (t : Table b p k) (d : Shifts b p) :
    collision (fun j => (t j).1.val) d = (Occ.collisions a (occ d (rows t)) Finset.univ.toList : ℝ) := by
  let f := fun x : Blocks b p => conflict (fun j => (t j).1.val) x.2 x.1 d
  have rhs : collision (fun j => (t j).1.val) d = ∑ x ∈ rows t, f x := by
    unfold rows assemble
    rw [sum_filter,Fintype.sum_prod_type,sum_comm]
    simp only [collision,f,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [rhs,←sum_fiberwise _ (group d),Occ.collisions,←List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset,Nat.cast_sum]
  apply sum_congr rfl
  intro g _
  let s := (rows t).filter fun x => group d x = g
  have id (x) (m : x ∈ s) : f x = (if 2 ≤ s.card then (1:ℝ) else 0) := by
    obtain ⟨hx,e⟩ := mem_filter.mp m
    simp only [f,conflict,conflict_iff t d x hx,e]
    rfl
  rw [sum_congr rfl id,sum_const,nsmul_eq_mul,Occ.bad]
  change (s.card:ℝ) * _ = ((if 2 ≤ s.card then s.card else 0 : ℕ):ℝ)
  split <;> simp_all
#print axioms collision_eq
end BitScale.Shift
