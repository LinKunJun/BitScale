import OccSplit
import OrderF
import RotationPattern
namespace BitScale.Occ
open Finset Minor Shift OrderF
noncomputable section
variable {b p : ℕ}

def lineup (perm : Children b p) (d : Shifts b p) (g : Groups p) :=
  groupList (group d) (rank perm) (rank_inj perm) g
def nBits (b s : ℕ) := if 4*s < b then 0 else s - s/4000000
def width (perm : Children b p) (d : Shifts b p) (g : Groups p) :=
  nBits b (lineup perm d g).length
theorem asSet (perm : Children b p) (d : Shifts b p) (g : Groups p) :
    (lineup perm d g).toFinset = groupSet d g := by
  ext i; simp [lineup,groupSet,group_mem]

theorem byGroup (perm : Children b p) (d : Shifts b p) (g : Groups p)
    (x : Blocks b p) : x ∈ lineup perm d g ↔ group d x = g :=
  group_mem _ _ _ _ _

theorem childInj (perm : Children b p) (d : Shifts b p) (g : Groups p) :
    Set.InjOn Prod.snd {x | x ∈ lineup perm d g} := by
  rintro ⟨t,j⟩ a ⟨u,k⟩ b e
  change j=k at e
  subst k
  have eq := congrArg Fin.val (((byGroup perm d g _).mp a).trans ((byGroup perm d g _).mp b).symm)
  exact Prod.ext (Fin.ext (Nat.add_right_cancel eq)) rfl

theorem order (perm : Children b p) (d : Shifts b p) (g : Groups p) :
    (lineup perm d g).Pairwise (fun x y => x.2 < y.2) := by
  have h := List.pairwise_map.mp (group_sorted (group d) (rank perm) (rank_inj perm) g)
  apply h.imp_of_mem
  intro x y hx hy lt
  rcases lt_trichotomy x.2 y.2 with l|l|l
  · exact l
  · exact (lt.ne (congrArg _ (childInj perm d g hx hy l))).elim
  · exact (lt_asymm lt (show rank perm y < rank perm x from
      colLower (x:=(perm y.2 y.1,y.2)) (y:=(perm x.2 x.1,x.2)) l)).elim

theorem children (perm : Children b p) (d : Shifts b p) (g : Groups p)
    (j : Fin b) :
    j ∈ (lineup perm d g).map Prod.snd ↔ (d j).val ≤ g.val ∧ g.val < (d j).val+p := by
  constructor
  · intro h
    obtain ⟨⟨t,k⟩,mem,rfl⟩ := List.mem_map.mp h
    have h := congrArg Fin.val ((byGroup perm d g _).mp mem)
    simp only [group] at h
    dsimp only; omega
  · rintro ⟨a,c⟩
    let i : Fin p := ⟨g.val-(d j).val,by omega⟩
    exact List.mem_map.mpr ⟨(i,j),(byGroup _ _ _ _).mpr (Fin.ext (Nat.sub_add_cancel a)),rfl⟩

theorem lengthLe (perm : Children b p) (d : Shifts b p) (g : Groups p) :
    (lineup perm d g).length ≤ b := by
  have h := (List.pairwise_map.mpr (order perm d g) :
    ((lineup perm d g).map Prod.snd).Pairwise (· < ·)).nodup
  have l := card_le_univ ((lineup perm d g).map Prod.snd).toFinset
  simpa only [List.toFinset_card_of_nodup h,List.length_map,Fintype.card_fin] using l

theorem atPlace (perm : Children b p) (d : Shifts b p) (g : Groups p)
    (x : Blocks b p) (l t : List (Blocks b p)) (e : lineup perm d g = l++x::t) :
    pay x.2 x.1 d = logWeight b (lineup perm d g).length t.length := by
  let j := x.2
  let u := l.map Prod.snd
  let v := t.map Prod.snd
  let all := (lineup perm d g).map Prod.snd
  have split : all = u ++ j::v := by simp only [all,e,List.map_append,List.map_cons]; rfl
  have sorted : all.Pairwise (· < ·) := List.pairwise_map.mpr (order perm d g)
  have nd := sorted.nodup
  rw [split] at sorted
  obtain ⟨_,tail,earlier⟩ := List.pairwise_append.mp sorted
  obtain ⟨later,tnd⟩ := List.pairwise_cons.mp tail
  have mem : j ∈ all := by simp [split]
  have a : ((others j).filter fun k => (d k).val ≤ g.val ∧ g.val < (d k).val+p) = all.toFinset.erase j := by
    ext k; simp [others,all,children]
  have c : ((Ioi j).filter fun k => (d k).val ≤ g.val ∧ g.val < (d k).val+p) = v.toFinset := by
    ext k
    rw [mem_filter,←children perm d g k,mem_Ioi,List.mem_toFinset]
    change j<k ∧ k∈all ↔ k∈v
    rw [split,List.mem_append,List.mem_cons]
    constructor
    · rintro ⟨gt,h|eq|m⟩
      · exact (lt_asymm gt (earlier k h j (by simp))).elim
      · exact (gt.ne eq.symm).elim
      · exact m
    · exact fun h => ⟨later k h,.inr (.inr h)⟩
  have eq : x.1.val + (d j).val = g.val := congrArg Fin.val
    ((byGroup perm d g x).mp (by rw [e];simp))
  change logWeight b (hits (x.1.val+(d j).val) (others j) d+1)
    (hits (x.1.val+(d j).val) (Ioi j) d) = _
  rw [eq,hits,hits,a,c,card_erase_add_one (List.mem_toFinset.mpr mem),
    List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup tnd.nodup]
  simp only [all,v,List.length_map]
end
end BitScale.Occ

namespace BitScale.Occ
open Minor Shift OrderF Real
noncomputable section
variable {b p : ℕ}

theorem widthLaw (perm : Children b p) (d : Shifts b p) (g : Groups p)
    (big : 10000000 ≤ log (b:ℝ)) :
    ∃ l t : List (Blocks b p), lineup perm d g = l++t ∧ width perm d g = l.length ∧
      ((l=[] ∧ ∀ i ∈ t, exp (pay i.2 i.1 d) = 1/4) ∨
        ((b:ℝ) ≤ 32000000*t.length ∧
        (∀ i ∈ l, exp (pay i.2 i.1 d) = exp (log (b:ℝ)/4000)) ∧
        ∀ i ∈ t, exp (pay i.2 i.1 d) = ((b:ℝ)^3)⁻¹)) := by
  let L := lineup perm d g
  by_cases small : 4*L.length < b
  · refine ⟨[],L,rfl,by simp [width,nBits,show 4*(lineup perm d g).length < b from small],.inl ⟨rfl,?_⟩⟩
    intro i hi
    obtain ⟨a,t,e⟩ := List.append_of_mem hi
    rw [atPlace perm d g i a t e]
    change exp (logWeight b L.length _) = _
    rw [logWeight,ite_eq_left small,exp_neg,exp_log (by norm_num)]
    ring
  · let a := L.length - L.length/4000000
    let l := L.take a
    let t := L.drop a
    have e : L = l++t := (List.take_append_drop _ _).symm
    have ll : l.length = a := by simp [l,show a ≤ L.length from Nat.sub_le _ _]
    have tt : t.length = L.length/4000000 := by
      unfold t a;rw [List.length_drop]; omega
    have n : width perm d g = l.length := by
      change nBits b L.length = _
      rw [nBits,ite_eq_right small,ll]
    have pos : 0 < (b:ℝ) := by
      by_contra! g
      rw [le_antisymm g (Nat.cast_nonneg _),log_zero] at big;norm_num at big
    refine ⟨l,t,e,n,.inr ⟨?_,?_,?_⟩⟩
    · rw [tt];exact Rotation.floorBudget _ _ big (le_of_not_gt small)
    · intro i hi
      obtain ⟨u,v,m⟩ := List.append_of_mem hi
      have h : L = u ++ i::(v++t) := by rw [e,m]; simp
      rw [atPlace perm d g i u (v++t) h]
      have k : L.length/4000000 ≤ (v++t).length := by rw [List.length_append];omega
      change exp (logWeight b L.length _) = _
      rw [logWeight,ite_eq_right small,ite_eq_left k]
    · intro i hi
      obtain ⟨u,v,m⟩ := List.append_of_mem hi
      have h : L = (l++u) ++ i::v := by rw [e,m,List.append_assoc]
      rw [atPlace perm d g i (l++u) v h]
      have k : ¬ L.length/4000000 ≤ v.length := by rw [m,List.length_append,List.length_cons] at tt;omega
      change exp (logWeight b L.length _) = _
      rw [logWeight,ite_eq_right small,ite_eq_right k]
      rw [neg_mul,exp_neg,show (3:ℝ)*log (b:ℝ) = log ((b:ℝ)^3) by rw [log_pow]; norm_num,
        exp_log (by positivity)]
#print axioms widthLaw
end
end BitScale.Occ
