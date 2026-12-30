import Boundary

namespace Boundary
open KleinSwap BitScale Finset

variable {R V : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G : V → V → Prop} {src : ℕ → V} {n : ℕ}

noncomputable def entry (H : R) (i j : ℕ) :=
  if i ≤ j then ((j-i : ℕ):R)*H else ((i-j : ℕ):R)*H

theorem entryMonge (H : R) (pos : 0 ≤ H) {i j a b : ℕ} (ij : i ≤ j) (ab : a ≤ b) :
    entry H i a + entry H j b ≤ entry H i b + entry H j a := by
  let dist := fun x y : ℕ => if x ≤ y then y-x else x-y
  have eq (x y) : entry H x y = (dist x y : R)*H := by unfold entry dist; split <;> rfl
  have le : dist i a + dist j b ≤ dist i b + dist j a := by
    unfold dist
    split_ifs <;> omega
  simp only [eq,←add_mul,←Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) pos

def underlying (G : V → V → Prop) (x y : V) := G x y ∨ G y x

/-- The alternating-terminal condition on the undirected host, the
combinatorial form of the disjoint-arcs obstruction in a disk. -/
def Alternating (G : V → V → Prop) (src : ℕ → V) (n : ℕ) : Prop :=
  ∀ a b c : ℕ, a < b → b < c → c ≤ n →
  ∀ z : V, (∀ y, ¬ G z y) →
  ∀ p q, Walk (underlying G) (src a) (src c) p →
    Walk (underlying G) (src b) z q →
    ∃ x, x ∈ vertices (src c) p ∧ x ∈ vertices z q

theorem walkCut {s t x : V} {p : Route V} (h : Walk G s t p)
    (hx : x ∈ vertices t p) :
    ∃ l r, Walk G s x l ∧ Walk G x t r ∧ l ++ r = p := by
  induction h with
  | nil =>
    simp [vertices] at hx
    subst x
    exact ⟨[],[],.nil _,.nil _,rfl⟩
  | @step a u t p e tail ih =>
    rcases List.mem_cons.mp (show x ∈ a :: vertices t p from hx) with rfl|mem
    · exact ⟨[],_,.nil _,.step e tail,rfl⟩
    · obtain ⟨l,r,f,g,rfl⟩ := ih mem
      exact ⟨_,_,.step e f,g,rfl⟩

theorem climb (rank : V → ℕ) (top : ∀ x y, G x y → rank x < rank y)
    {x y p} (h : Walk G x y p) : rank x ≤ rank y := by
  induction h with
  | nil => exact le_rfl
  | step e _ ih => exact le_trans (top _ _ e).le ih

theorem toSink [Fintype V] (rank : V → ℕ) (top : ∀ x y, G x y → rank x < rank y)
    (v : V) : ∃ z p, Walk G v z p ∧ ∀ y, ¬G z y := by
  classical
  let S := univ.filter fun z => ∃ p, Walk G v z p
  have h : S.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,[],.nil _⟩⟩
  obtain ⟨z,m,max⟩ := exists_max_image S rank h
  obtain ⟨p,hp⟩ := (mem_filter.mp m).2
  refine ⟨z,p,hp,fun y e => ?_⟩
  exact (not_le.mpr (top _ _ e)) (max y (mem_filter.mpr
    ⟨mem_univ _,_,hp.join (.step e (.nil y))⟩))

theorem forgetOrder {s t p} (h : Walk G s t p) : Walk (underlying G) s t p := by
  induction h with
  | nil => exact .nil _
  | step e _ ih => exact .step (.inl e) ih

theorem reverseWalk {s t p} (h : Walk G s t p) :
    ∃ q, Walk (underlying G) t s q ∧ ∀ x ∈ vertices s q, x ∈ vertices t p := by
  induction h with
  | nil => exact ⟨[],.nil _,fun _ h => h⟩
  | @step s u t p e tail ih =>
    obtain ⟨q,g,sub⟩ := ih
    refine ⟨_,g.join (.step (.inr e) (.nil _)),?_⟩
    intro x hx
    simp [vertices] at hx
    rcases hx with a|a|a
    · exact List.mem_cons_of_mem _ (sub x (by simp [vertices,a]))
    · exact List.mem_cons_of_mem _ (sub x (by simp [vertices,a]))
    · subst x; exact List.mem_cons_self

theorem concatVertex {x s t u : V} {p q} (m : x ∈ vertices t (p ++ q))
    (_hp : Walk G s u p) (_hq : Walk G u t q) :
    x ∈ vertices u p ∨ x ∈ vertices t q := by
  simp only [vertices,List.map_append,List.mem_append] at *
  tauto

theorem forcedCross [Fintype V] (cross : Alternating G src n)
    (rank : V → ℕ) (top : ∀ x y, G x y → rank x < rank y)
    {a b c : ℕ} (ab : a < b) (bc : b < c) (cn : c ≤ n)
    {u v : V} (e : G u v) {A B C}
    (ha : Walk G (src a) u A) (hb : Walk G (src b) v B) (hc : Walk G (src c) u C) :
    ∃ x, (x ∈ vertices u A ∨ x ∈ vertices u C) ∧ x ∈ vertices v B := by
  obtain ⟨z,D,hd,sink⟩ := toSink rank top v
  obtain ⟨R,hr,subset⟩ := reverseWalk hc
  have ua := forgetOrder ha
  have ub := forgetOrder hb
  have ud := forgetOrder hd
  obtain ⟨x,l,r⟩ := cross a b c ab bc cn z sink _ _ (ua.join hr) (ub.join ud)
  have left := (concatVertex l ua hr).imp_right (subset x)
  refine ⟨x,left,?_⟩
  rcases concatVertex r ub ud with h|h
  · exact h
  obtain ⟨q,_,w,_,_⟩ := walkCut hd h
  have up := climb rank top w
  have down : rank x ≤ rank u := by
    rcases left with h|h
    · obtain ⟨_,_,_,g,_⟩ := walkCut ha h
      exact climb rank top g
    · obtain ⟨_,_,_,g,_⟩ := walkCut hc h
      exact climb rank top g
  exact (not_le.mpr (top _ _ e) (le_trans up down)).elim

end Boundary

namespace Boundary
open KleinSwap BitScale Finset
variable {V R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G : V → V → Prop} {src : ℕ → V} {n : ℕ}
variable {w : Edge V → R} {d : ℕ → V → R} {H : R}

theorem exchangeForbidden
    (best : ∀ i ≤ n, ∀ a ≤ n, ∀ v p, Walk G (src a) v p → d i v ≤ entry H i a + cost w p)
    {u v : V} {i j a b : ℕ} {A B : Route V}
    (ip : i ≤ n) (jp : j ≤ n) (ap : a ≤ n) (bp : b ≤ n)
    (ha : Walk G (src a) u A) (hb : Walk G (src b) v B)
    (ea : d i u = entry H i a + cost w A) (eb : d j v = entry H j b + cost w B)
    (peak : slack w d i (u,v) < slack w d j (u,v)) :
    entry H i a + entry H j b < entry H i b + entry H j a ∧
      ∀ x, x ∈ vertices u A → x ∉ vertices v B := by
  simp only [slack,gradient] at peak
  constructor
  · linarith only [peak, ea, eb, best i ip b bp v B hb,best j jp a ap u A ha]
  · intro x ax bx
    obtain ⟨p,q,lp,rp,rfl⟩ := walkCut ha ax
    obtain ⟨r,s,lr,rs,rfl⟩ := walkCut hb bx
    have l := best i ip a ap _ _ (lp.join rs)
    have r' := best j jp b bp _ _ (lr.join rp)
    rw [cost_join] at l r' ea eb
    linarith only [peak,ea,eb,l,r']

theorem arcValley [Fintype V] (cross : Alternating G src n) (rank : V → ℕ)
    (top : ∀ x y, G x y → rank x < rank y) (pos : 0 ≤ H)
    (realized : ∀ i ≤ n, ∀ v, ∃ a ≤ n, ∃ p, Walk G (src a) v p ∧
      d i v = entry H i a + cost w p)
    (best : ∀ i ≤ n, ∀ a ≤ n, ∀ v p, Walk G (src a) v p →
      d i v ≤ entry H i a + cost w p)
    (u v : V) (e : G u v) : Valley (fun j => slack w d j (u,v)) n := by
  intro i j k ij jk kn
  by_contra! peak
  have ip : i ≤ n := by omega
  have jp : j ≤ n := by omega
  obtain ⟨a,ap,A,ha,ea⟩ := realized i ip u
  obtain ⟨b,bp,B,hb,eb⟩ := realized j jp v
  obtain ⟨c,cp,C,hc,ec⟩ := realized k kn u
  obtain ⟨x,y⟩ := max_lt_iff.mp peak
  obtain ⟨ab,da⟩ := exchangeForbidden best ip jp ap bp ha hb ea eb x
  obtain ⟨cb,dc⟩ := exchangeForbidden best kn jp cp bp hc hb ec eb y
  have lab : a < b := lt_of_not_ge fun ba => (not_le.mpr ab) (entryMonge H pos ij ba)
  have lbc : b < c := by
    by_contra! r
    linarith only [cb,entryMonge H pos jk r]
  obtain ⟨z,m,t⟩ := forcedCross cross rank top lab lbc cp e ha hb hc
  exact m.elim (fun h => da z h t) (fun h => dc z h t)

#print axioms entryMonge
#print axioms forcedCross
#print axioms arcValley
end Boundary
