import GateDefs
namespace BitScale.Width
open Finset
namespace Gate
variable {V : Type} [DecidableEq V] {w s : ℕ} {G : V → V → Prop}
abbrev Bag (V : Type) := Finset V × Finset V

def Good (s w : ℕ) (W : Finset V) (b : Bag V) :=
  b.1 ⊆ W ∧ b.2 ⊆ b.1 ∧ (b.1 \ b.2).card < s ∧ b.2.card ≤ 2*w

def meet (b c : Bag V) :=
  ∀ x ∈ b.1, x ∈ c.1 → x ∈ b.2 ∧ x ∈ c.2

structure Arm (G : V → V → Prop) (s w : ℕ) (P W : Finset V) where
  R : Finset V
  A : Finset V
  D : Finset (Bag V)
  sub : P ⊆ R
  inside : R ⊆ W
  boundary : A ⊆ R
  aw : A.card ≤ w
  valid : ∀ b ∈ D, Good s w W b
  dis : ∀ b ∈ D, ∀ c ∈ D, b ≠ c → meet b c
  past : ∀ b ∈ D, meet b (R,A)
  full : ∀ x ∈ W, x ∈ R ∨ ∃ b ∈ D, x ∈ b.1
  arc : ∀ x ∈ W, ∀ y ∈ W, G x y →
    (x ∈ R ∧ y ∈ R) ∨ ∃ b ∈ D, x ∈ b.1 ∧ y ∈ b.1

variable {P Q L T W : Finset V}

def mass (a : Arm G s w P W) := (a.R \ (P ∪ a.A)).card

def Fit (a : Arm G s w P W) (k b : ℕ) :=
  b ≤ 1 ∧ b ≤ k ∧ (b=0 → a.A=∅) ∧ a.D.card ≤ 2*k ∧
  mass a < s ∧ s*(k+b) + 2*mass a ≤ 2*(W \ P).card

theorem finish (a : Arm G s w P W) (small : P.card ≤ w) (ms : mass a < s) :
    ∃ e : Arm G s w P W, e.R = P ∧ e.A = P ∧ e.D.card ≤ a.D.card + 1 := by
  classical
  let u : Bag V := (a.R,P ∪ a.A)
  have gu : Good s w W u := by
    refine ⟨a.inside,union_subset a.sub a.boundary,ms,?_⟩
    exact (card_union_le _ _).trans (by linarith only [small,a.aw])
  refine ⟨⟨P,P,insert u a.D,Subset.refl _,a.sub.trans a.inside,Subset.refl _,small,
    ?_,?_,?_,?_,?_⟩, rfl,rfl,card_insert_le _ _⟩
  · intro b h
    rcases mem_insert.mp h with rfl|m
    · exact gu
    · exact a.valid b m
  · intro b hb c hc ne
    rcases mem_insert.mp hb with rfl|m
    · have f := a.past c ((mem_insert.mp hc).resolve_left (Ne.symm ne))
      exact fun x hx hy => ⟨mem_union_right _ (f x hy hx).2,(f x hy hx).1⟩
    · rcases mem_insert.mp hc with rfl|n
      · have f := a.past b m
        exact fun x hx hy => ⟨(f x hx hy).1,mem_union_right _ (f x hx hy).2⟩
      · exact a.dis b m c n ne
  · intro b hb x hx hy
    rcases mem_insert.mp hb with rfl|m
    · exact ⟨mem_union_left _ hy,hy⟩
    · exact ⟨(a.past b m x hx (a.sub hy)).1,hy⟩
  · intro x hx
    right
    rcases a.full x hx with m|⟨b,hb,z⟩
    · exact ⟨u,mem_insert_self _ _,m⟩
    · exact ⟨b,mem_insert_of_mem hb,z⟩
  · intro x hx y hy g
    right
    rcases a.arc x hx y hy g with m|⟨b,hb,z⟩
    · exact ⟨u,mem_insert_self _ _,m⟩
    · exact ⟨b,mem_insert_of_mem hb,z⟩

theorem merge (a : Arm G s w Q L) (b : Arm G s w Q T)
    (pl : P ∩ L ⊆ Q) (pt : P ∩ T ⊆ Q) (lt : L ∩ T ⊆ Q)
    (cut : ∀ x ∈ P ∪ L ∪ T, ∀ y ∈ P ∪ L ∪ T, G x y →
       (x ∈ P ∧ y ∈ P) ∨ (x ∈ L ∧ y ∈ L) ∨ (x ∈ T ∧ y ∈ T))
    (size : (a.A ∪ b.A).card ≤ w) :
    ∃ e : Arm G s w P (P ∪ L ∪ T), e.R = P ∪ a.R ∪ b.R ∧ e.A = a.A ∪ b.A ∧
      e.D.card ≤ a.D.card + b.D.card := by
  let B := P ∪ a.R ∪ b.R
  have subL : L ⊆ P ∪ L ∪ T := fun _ h => mem_union_left _ (mem_union_right _ h)
  have subT : T ⊆ P ∪ L ∪ T := subset_union_right
  have delL (x) (h : x ∈ L) (m : x ∈ B) : x ∈ a.R := by
    simp only [B,mem_union] at m
    rcases m with (i|i)|i
    · exact a.sub (pl (mem_inter.mpr ⟨i,h⟩))
    · exact i
    · exact a.sub (lt (mem_inter.mpr ⟨h,b.inside i⟩))
  have delT (x) (h : x ∈ T) (m : x ∈ B) : x ∈ b.R := by
    simp only [B,mem_union] at m
    rcases m with (i|i)|i
    · exact b.sub (pt (mem_inter.mpr ⟨i,h⟩))
    · exact b.sub (lt (mem_inter.mpr ⟨a.inside i,h⟩))
    · exact i
  have cross (u) (hu : u ∈ a.D) (v) (hv : v ∈ b.D) : meet u v := by
    intro x hx hy
    have q := lt (mem_inter.mpr ⟨(a.valid _ hu).1 hx,(b.valid _ hv).1 hy⟩)
    exact ⟨(a.past _ hu x hx (a.sub q)).1,(b.past _ hv x hy (b.sub q)).1⟩
  have pa : P ⊆ B := fun _ h => mem_union_left _ (mem_union_left _ h)
  have la : a.R ⊆ B := fun _ h => mem_union_left _ (mem_union_right _ h)
  have rb : b.R ⊆ B := subset_union_right
  refine ⟨⟨B,a.A ∪ b.A,a.D ∪ b.D,pa,union_subset_union (union_subset_union (Subset.refl _) a.inside) b.inside,
    union_subset (a.boundary.trans la) (b.boundary.trans rb),size,?_,?_,?_,?_,?_⟩,
    rfl,rfl,card_union_le _ _⟩
  · intro v h
    rcases mem_union.mp h with h|h
    · exact ⟨(a.valid _ h).1.trans subL,(a.valid _ h).2⟩
    · exact ⟨(b.valid _ h).1.trans subT,(b.valid _ h).2⟩
  · intro u hu v hv ne
    rcases mem_union.mp hu with h|h <;> rcases mem_union.mp hv with i|i
    · exact a.dis _ h _ i ne
    · exact cross _ h _ i
    · exact fun x hu hv => (cross _ i _ h x hv hu).symm
    · exact b.dis _ h _ i ne
  · intro u h x hx hy
    rcases mem_union.mp h with h|h
    · have f := a.past _ h x hx (delL x ((a.valid _ h).1 hx) hy)
      exact ⟨f.1,mem_union_left _ f.2⟩
    · have f := b.past _ h x hx (delT x ((b.valid _ h).1 hx) hy)
      exact ⟨f.1,mem_union_right _ f.2⟩
  · intro x h
    simp only [mem_union] at h
    rcases h with (m|m)|m
    · exact .inl (pa m)
    · rcases a.full x m with t|⟨u,h,g⟩
      · exact .inl (la t)
      · exact .inr ⟨u,mem_union_left _ h,g⟩
    · rcases b.full x m with t|⟨u,h,g⟩
      · exact .inl (rb t)
      · exact .inr ⟨u,mem_union_right _ h,g⟩
  · intro x hx y hy e
    rcases cut x hx y hy e with ⟨xl,yl⟩|⟨xl,yl⟩|⟨xl,yl⟩
    · exact .inl ⟨pa xl,pa yl⟩
    · rcases a.arc _ xl _ yl e with ⟨x',y'⟩|⟨u,h,g⟩
      · exact .inl ⟨la x',la y'⟩
      · exact .inr ⟨u,mem_union_left _ h,g⟩
    · rcases b.arc _ xl _ yl e with ⟨x',y'⟩|⟨u,h,g⟩
      · exact .inl ⟨rb x',rb y'⟩
      · exact .inr ⟨u,mem_union_right _ h,g⟩

end Gate
end BitScale.Width

namespace BitScale.Width.Gate
open Finset
variable {V : Type} [DecidableEq V] {w s : ℕ} {G : V → V → Prop}
variable {P Q L T : Finset V}

theorem massBudget (ql : Q ⊆ L) (pl : P ∩ L ⊆ Q) (pt : P ∩ T ⊆ Q) (lt : L ∩ T ⊆ Q) :
    (L \ Q).card + (T \ Q).card + (Q \ P).card ≤ ((P ∪ L ∪ T) \ P).card := by
  have dis : Disjoint (L \ Q) (T \ Q) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (lt (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩))
  have endDis : Disjoint ((L \ Q) ∪ (T \ Q)) (Q \ P) := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with m|m <;> exact (mem_sdiff.mp m).2 (mem_sdiff.mp hy).1
  have sub : ((L \ Q) ∪ (T \ Q)) ∪ (Q \ P) ⊆ ((P ∪ L ∪ T) \ P) := by
    intro x hx
    simp only [mem_union,mem_sdiff] at *
    rcases hx with (⟨h,i⟩|⟨h,i⟩)|⟨h,i⟩
    · exact ⟨.inl (.inr h),fun f => i (pl (mem_inter.mpr ⟨f,h⟩))⟩
    · exact ⟨.inr h,fun f => i (pt (mem_inter.mpr ⟨f,h⟩))⟩
    · exact ⟨.inl (.inr (ql h)),i⟩
  rw [←card_union_of_disjoint dis,←card_union_of_disjoint endDis]
  exact card_le_card sub

theorem activeMass (a : Arm G s w Q L) (b : Arm G s w Q T)
    (e : Arm G s w P (P ∪ L ∪ T)) (r : e.R = P ∪ a.R ∪ b.R)
    (t : e.A = a.A ∪ b.A) :
    mass e ≤ mass a + mass b + (Q \ P).card := by
  let X := a.R \ (Q ∪ a.A)
  let Y := b.R \ (Q ∪ b.A)
  have sub : e.R \ (P ∪ e.A) ⊆ X ∪ Y ∪ (Q \ P) := by
    intro x hx
    simp only [mem_sdiff,r,mem_union,t,not_or,X,Y] at hx ⊢
    by_cases y : x ∈ Q
    · exact .inr ⟨y,hx.2.1⟩
    · tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem decompose (pos : 0 < s) {P W : Finset V} (h : Pieces G w P W) :
    ∃ (a : Arm G s w P W) (k b : ℕ), Fit a k b := by
  induction h with
  | leaf P =>
    let a : Arm G s w P P :=
      ⟨P,∅,∅,Subset.refl _,Subset.refl _,empty_subset _,by simp,
        by simp,by simp,by simp,fun _ h => .inl h,fun _ h _ k _ => .inl ⟨h,k⟩⟩
    exact ⟨a,0,0,by simp [Fit,mass,a,pos]⟩
  | join P Q L T small ql qt pl pt lt cut _ _ il it =>
    obtain ⟨a,k,i,hk,ik,ak,dk,mk,bk⟩ := il
    obtain ⟨b,l,j,hl,jl,bl,dl,ml,bt⟩ := it
    have budget := massBudget ql pl pt lt
    have bound : s*(k+i)+2*mass a + (s*(l+j)+2*mass b)+2*(Q \ P).card ≤
        2*((P ∪ L ∪ T) \ P).card := by omega
    by_cases close : s ≤ mass a + mass b + (Q \ P).card ∨ 2 ≤ i+j
    · obtain ⟨a',ra,aa,da⟩ := finish a small mk
      obtain ⟨b',rb,ab,db⟩ := finish b small ml
      obtain ⟨e,r,t,f⟩ := merge a' b' pl pt lt cut (by simpa [aa,ab])
      have em : mass e = 0 := by
        unfold mass; rw [r,t,ra,rb,aa,ab]; simp
      refine ⟨e,k+l+1,1,by omega,by omega,by simp,by omega,by omega,?_⟩
      rw [em]
      simp only [Nat.mul_add, Nat.mul_one] at bound ⊢
      rcases close with c|c
      · omega
      · have z := Nat.mul_le_mul_left s c
        rw [Nat.mul_add] at z
        omega
    · have single : i=0 ∨ j=0 := by omega
      have w' : (a.A ∪ b.A).card ≤ w := by
        rcases single with h|h
        · simpa [ak h] using b.aw
        · simpa [bl h] using a.aw
      obtain ⟨e,r,t,f⟩ := merge a b pl pt lt cut w'
      have em := activeMass a b e r t
      refine ⟨e,k+l,i+j,by omega,by omega,?_,by omega,by omega,?_⟩
      · intro eq
        rw [t,ak (by omega),bl (by omega),union_self]
      · simp only [Nat.mul_add] at bound ⊢
        omega
#print axioms decompose
end BitScale.Width.Gate

namespace BitScale.Width.Gate
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {w s : ℕ} {G : V → V → Prop}
def allBlocks (a : Arm G s w ∅ univ) := insert (a.R,a.A) a.D

theorem blocksGood (a : Arm G s w ∅ univ) (small : mass a < s)
    {u : Bag V} (hu : u ∈ allBlocks a) : Good s w univ u := by
  rcases mem_insert.mp hu with rfl|m
  · exact ⟨a.inside,a.boundary,by simpa [mass] using small,by have := a.aw; simp; omega⟩
  · exact a.valid _ m

theorem blocksMeet (a : Arm G s w ∅ univ)
    {u : Bag V} (hu : u ∈ allBlocks a) {v : Bag V} (hv : v ∈ allBlocks a) (ne : u ≠ v) : meet u v := by
  rcases mem_insert.mp hu with rfl|m
  · have z := a.past v ((mem_insert.mp hv).resolve_left (Ne.symm ne))
    exact fun x h g => (z x g h).symm
  · rcases mem_insert.mp hv with rfl|q
    · exact a.past u m
    · exact a.dis _ m _ q ne

theorem blocksEdge (a : Arm G s w ∅ univ) (x y : V) (g : G x y ∨ G y x) :
    ∃ u ∈ allBlocks a, x ∈ u.1 ∧ y ∈ u.1 := by
  rcases g with e|e
  · rcases a.arc _ (mem_univ _) _ (mem_univ _) e with h|⟨u,m,h⟩
    · exact ⟨_,mem_insert_self _ _,h⟩
    · exact ⟨u,mem_insert_of_mem m,h⟩
  · rcases a.arc _ (mem_univ _) _ (mem_univ _) e with h|⟨u,m,h⟩
    · exact ⟨_,mem_insert_self _ _,h.symm⟩
    · exact ⟨u,mem_insert_of_mem m,h.symm⟩

def gates (a : Arm G s w ∅ univ) := (allBlocks a).biUnion Prod.snd
def dict (a : Arm G s w ∅ univ) := (allBlocks a).biUnion (fun u => u.2 ×ˢ u.2)

theorem cover (a : Arm G s w ∅ univ) (ms : mass a < s) :
    GateCover G s (gates a) (dict a) := by
  have proj {u : Bag V} (hu : u ∈ allBlocks a) (x : V) (gx : x ∈ gates a)
      (hx : x ∈ u.1) : x ∈ u.2 := by
    obtain ⟨v,hv,mem⟩ := mem_biUnion.mp gx
    by_cases e : u = v
    · subst v; exact mem
    · exact (blocksMeet a hu hv e x hx ((blocksGood a ms hv).2.1 mem)).1
  constructor
  · intro x y g xi yi
    obtain ⟨u,h,m,n⟩ := blocksEdge a x y (.inl g)
    exact mem_biUnion.mpr ⟨u,h,mem_product.mpr ⟨proj h x xi m,proj h y yi n⟩⟩
  · intro x notgate
    obtain ⟨u,h,m⟩ : ∃ u ∈ allBlocks a, x ∈ u.1 := by
      rcases a.full x (mem_univ _) with g|⟨u,h,m⟩
      · exact ⟨_,mem_insert_self _ _,g⟩
      · exact ⟨_,mem_insert_of_mem h,m⟩
    have sub : u.2 ⊆ gates a := fun y hy => mem_biUnion.mpr ⟨u,h,hy⟩
    refine ⟨u.1 \ u.2,u.2,mem_sdiff.mpr ⟨m,mt (@sub x) notgate⟩,
      (blocksGood a ms h).2.2.1,?_,sub,?_,?_⟩
    · intro y hy g
      exact (mem_sdiff.mp hy).2 (proj h y g (mem_sdiff.mp hy).1)
    · intro y hy z edge
      obtain ⟨v,hv,vy,vz⟩ := blocksEdge a y z edge
      have eq : u = v := by
        by_contra ne
        exact (mem_sdiff.mp hy).2 (blocksMeet a h hv ne y (mem_sdiff.mp hy).1 vy).1
      subst v
      by_cases gz : z ∈ u.2
      · exact .inr gz
      · exact .inl (mem_sdiff.mpr ⟨vz,gz⟩)
    · intro y hy z hz
      exact mem_biUnion.mpr ⟨u,h,mem_product.mpr ⟨hy,hz⟩⟩

theorem dictBound (a : Arm G s w ∅ univ) (k b : ℕ) (f : Fit a k b) :
    (dict a).card * s ≤ 16*w^2*Fintype.card V := by
  obtain ⟨_,_,zero,small,ms,budget⟩ := f
  have n : s*(k+b) ≤ 2*Fintype.card V := by simp at budget; omega
  have cost (u : Bag V) : (u.2 ×ˢ u.2).card = u.2.card * u.2.card := card_product _ _
  have done : (a.D.biUnion fun u => u.2 ×ˢ u.2).card ≤ (2*k)*(4*w^2) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ a.D, 4*w^2 := by
        apply sum_le_sum
        intro u h
        have z := (a.valid u h).2.2.2
        rw [cost]
        exact (Nat.mul_le_mul z z).trans (by nlinarith)
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ small
  have rest : (a.A ×ˢ a.A).card ≤ (2*b)*(4*w^2) := by
    by_cases h : b = 0
    · simp [zero h]
    · rw [card_product]
      apply (Nat.mul_le_mul a.aw a.aw).trans
      rw [←sq]
      have hb : 1 ≤ b := by omega
      nlinarith only [Nat.mul_le_mul_right (w^2) hb, Nat.zero_le (w^2)]
  have total : (dict a).card ≤ 8*w^2*(k+b) := by
    unfold dict allBlocks
    rw [biUnion_insert]
    apply (card_union_le _ _).trans
    calc
      _ ≤ _ := Nat.add_le_add rest done
      _ = _ := by ring
  exact (Nat.mul_le_mul_right _ total).trans (by
    linarith only [Nat.mul_le_mul_left (8*w^2) n])
end BitScale.Width.Gate

namespace BitScale.Width
open Finset
theorem selectGates {V : Type} [Fintype V] [DecidableEq V] {G : V → V → Prop}
    {t : ℕ} (h : HasWidth G t) (s : ℕ) (pos : 0 < s) :
    ∃ gates D, GateCover G s gates D ∧ D.card*s ≤ 16*(t+1)^2*Fintype.card V := by
  obtain ⟨a,k,b,f⟩ := Gate.decompose pos h
  exact ⟨_,_,Gate.cover a f.2.2.2.2.1,Gate.dictBound a k b f⟩
#print axioms selectGates
end BitScale.Width
