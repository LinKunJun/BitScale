import GateTree

namespace BitScale.Width
open Finset
variable {V : Type} [DecidableEq V]

/-- Finite rooted tree of bags, given by the usual operation of attaching one
rooted tree as a new child of another root. No bound on the number of children.
Indices are root bag, union of bags, and ordered pairs occurring in a bag.
The overlap condition on attachment is exactly the running-intersection
condition across the new tree edge. -/
inductive RootedBags (w : ℕ) :
    Finset V → Finset V → (V → V → Prop) → Prop
| single (Q : Finset V) (small : Q.card ≤ w) :
    RootedBags w Q Q (fun x y => x ∈ Q ∧ y ∈ Q)
| attach {Q P L R : Finset V} {A B : V → V → Prop}
    (left : RootedBags w Q L A) (child : RootedBags w P R B)
    (overlap : L ∩ R ⊆ Q ∩ P) :
    RootedBags w Q (L ∪ R) (fun x y => A x y ∨ B x y)

def TreeDecomposition [Fintype V] (G : V → V → Prop) (t : ℕ) :=
  ∃ Q A, RootedBags (t+1) Q univ A ∧ ∀ x y, G x y → A x y

namespace RootedBags
variable {w : ℕ} {Q W : Finset V} {A : V → V → Prop}

theorem basic (h : RootedBags w Q W A) :
    Q.card ≤ w ∧ Q ⊆ W ∧
    (∀ x ∈ Q, ∀ y ∈ Q, A x y) ∧
    (∀ x y, A x y → x ∈ W ∧ y ∈ W) := by
  induction h with
  | single Q small =>
    exact ⟨small,Subset.refl _,fun _ x _ y => ⟨x,y⟩,fun _ _ p => p⟩
  | attach left child _ l r =>
    refine ⟨l.1,l.2.1.trans subset_union_left,fun x m y n => .inl (l.2.2.1 x m y n),?_⟩
    rintro x y (a|b)
    · obtain ⟨m,n⟩ := l.2.2.2 _ _ a
      exact ⟨mem_union_left _ m,mem_union_left _ n⟩
    · obtain ⟨m,n⟩ := r.2.2.2 _ _ b
      exact ⟨mem_union_right _ m,mem_union_right _ n⟩

theorem grow {G : V → V → Prop} (h : RootedBags w Q W A)
    (span : ∀ x ∈ W, ∀ y ∈ W, G x y → A x y) :
    Pieces G w Q W := by
  induction h with
  | single Q _ => exact .leaf Q
  | @attach Q P L R A B left child ol il ir =>
    obtain ⟨sq,ql,rootL,memL⟩ := basic left
    obtain ⟨sp,pr,rootR,memR⟩ := basic child
    have qR : Q ∩ R ⊆ P := by
      intro x m
      obtain ⟨a,b⟩ := mem_inter.mp m
      exact (mem_inter.mp (ol (mem_inter.mpr ⟨ql a,b⟩))).2
    have rL : L ∩ R ⊆ Q := ol.trans inter_subset_left
    have l := il (by
      intro x a y b e
      rcases span x (mem_union_left _ a) y (mem_union_left _ b) e with k|k
      · exact k
      · obtain ⟨u,v⟩ := memR _ _ k
        exact rootL x (rL (mem_inter.mpr ⟨a,u⟩)) y (rL (mem_inter.mpr ⟨b,v⟩)))
    have r := ir (by
      intro x a y b e
      rcases span x (mem_union_right _ a) y (mem_union_right _ b) e with k|k
      · obtain ⟨u,v⟩ := memL _ _ k
        exact rootR x (mem_inter.mp (ol (mem_inter.mpr ⟨u,a⟩))).2
          y (mem_inter.mp (ol (mem_inter.mpr ⟨v,b⟩))).2
      · exact k)
    have right : Pieces G w Q (Q ∪ R) := by
      have e : Q ∪ R ∪ P = Q ∪ R := union_eq_left.mpr (pr.trans subset_union_right)
      rw [←e]
      refine .join Q P R P sp pr (Subset.refl _) qR inter_subset_right inter_subset_right
        ?_ r (.leaf _)
      intro x hx y hy g
      rw [e] at hx hy
      have sub : Q ∪ R ⊆ L ∪ R := union_subset_union ql (Subset.refl _)
      rcases span x (sub hx) y (sub hy) g with k|k
      · have m (z : V) (a : z ∈ Q ∪ R) (b : z ∈ L) : z ∈ Q :=
          (mem_union.mp a).elim id (fun i => rL (mem_inter.mpr ⟨b,i⟩))
        exact .inl ⟨m x hx (memL _ _ k).1,m y hy (memL _ _ k).2⟩
      · exact .inr (.inl (memR _ _ k))
    have sep : L ∩ (Q ∪ R) ⊆ Q := by
      intro x m
      obtain ⟨a,b⟩ := mem_inter.mp m
      exact (mem_union.mp b).elim id (fun e => rL (mem_inter.mpr ⟨a,e⟩))
    have e : Q ∪ L ∪ (Q ∪ R) = L ∪ R := by
      rw [union_eq_right.mpr ql, ←union_assoc,union_eq_left.mpr ql]
    rw [←e]
    refine .join Q Q L (Q ∪ R) sq ql subset_union_left inter_subset_left
      inter_subset_left sep ?_ l right
    intro x hx y hy g
    rw [e] at hx hy
    rcases span _ hx _ hy g with k|k
    · exact .inr (.inl (memL _ _ k))
    · obtain ⟨a,b⟩ := memR _ _ k
      exact .inr (.inr ⟨mem_union_right _ a,mem_union_right _ b⟩)

end RootedBags

variable [Fintype V] {G : V → V → Prop} {t : ℕ}

theorem toWidth (h : TreeDecomposition G t) : HasWidth G t := by
  obtain ⟨Q,A,bags,cover⟩ := h
  obtain ⟨sq,qu,_,_⟩ := RootedBags.basic bags
  have full := RootedBags.grow (G:=G) bags (fun x _ y _ => cover x y)
  have e : (∅ : Finset V) ∪ univ ∪ Q = univ := by simp
  unfold HasWidth
  rw [←e]
  exact .join ∅ Q univ Q sq qu (Subset.refl _) (by simp) inter_subset_right
    inter_subset_right (fun _ _ _ _ _ => .inr (.inl ⟨mem_univ _,mem_univ _⟩)) full (.leaf _)

theorem gatesFromTree (h : TreeDecomposition G t) (s : ℕ) (pos : 0 < s) :
    ∃ gates D, GateCover G s gates D ∧ D.card*s ≤ 16*(t+1)^2*Fintype.card V :=
  selectGates (toWidth h) s pos

#print axioms gatesFromTree
end BitScale.Width
