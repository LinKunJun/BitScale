import PlanarLowerValid
import PlanarLowerDAG
import GateConvert
namespace BitScale.Chain
open Width Finset
open V
variable {d : ℕ}

noncomputable instance finiteGraph (d : ℕ) : Fintype (V d) :=
  Fintype.ofInjective (size (d:=d)).choose (size (d:=d)).choose_spec

def heightIndex : V d → ℕ
| a => 0
| b i => i.val
| m i _ => i.val+1

def stage (i : Fin d) := ({a,b i.succ,b i.castSucc}:Finset (V d))
def arm (i : Fin d) (j : Bool) := ({a,b i.succ,m i j}:Finset (V d))

theorem block (i : Fin d) :
    ∃ W A, RootedBags 3 (stage i) W A ∧
      (∀ x, x ∈ W ↔ x ∈ stage i ∨ x=m i false ∨ x=m i true) ∧
      (∀ x ∈ stage i, ∀ y ∈ stage i, A x y) ∧
      ∀ j, ∀ x ∈ arm i j, ∀ y ∈ arm i j, A x y := by
  have a := RootedBags.single (stage i) card_le_three
  have h (j) := RootedBags.single (arm i j) card_le_three
  have b := a.attach (h false) (Subset.refl _)
  have c := b.attach (h true) (by
    intro x hx
    simp only [stage,arm,mem_union,mem_inter,mem_insert,mem_singleton] at *
    aesop)
  refine ⟨_,_,c,?_,fun x hx y hy => .inl (.inl ⟨hx,hy⟩),?_⟩
  · intro x; simp [stage,arm];tauto
  · intro j x hx y hy
    cases j
    · exact .inl (.inr ⟨hx,hy⟩)
    · exact .inr ⟨hx,hy⟩

theorem spine (r : Fin (d+1)) :
    ∃ Q W A, RootedBags 3 Q W A ∧ a ∈ Q ∧ b r ∈ Q ∧
      (∀ x, x ∈ W ↔ heightIndex x ≤ r.val) ∧
      ∀ x ∈ W, ∀ y ∈ W, G x y → A x y := by
  induction r using Fin.induction with
  | zero =>
    let Q := ({a,b 0}:Finset (V d))
    refine ⟨_,_,_,RootedBags.single Q (card_le_two.trans (by decide)),by simp [Q],
      by simp [Q],?_,fun _ h _ g _ => ⟨h,g⟩⟩
    intro x
    cases x <;> simp [Q,heightIndex]
    all_goals omega
  | succ i ih =>
    obtain ⟨Q,W,A,r,ar,br,mem,cover⟩ := ih
    obtain ⟨R,D,u,v,main,leaf⟩ := block i
    have over : R ∩ W ⊆ stage i ∩ Q := by
      intro x h
      obtain ⟨s,t⟩ := mem_inter.mp h
      rw [v] at s
      rw [mem] at t
      simp only [stage,mem_insert,mem_singleton] at s
      rcases s with (rfl|rfl|rfl)|rfl|rfl
      · simp [stage,ar]
      · simp [heightIndex] at t
      · simp [stage,br]
      · simp [heightIndex] at t
      · simp [heightIndex] at t
    have full (x : V d) : x ∈ R ∪ W ↔ heightIndex x ≤ i.succ.val := by
      rw [mem_union,v,mem]
      cases x <;> simp [stage,heightIndex,Fin.ext_iff]
      all_goals first | omega | (rename_i j k;cases k <;> simp <;> omega)
    refine ⟨_,_,_,u.attach r over,by simp [stage],by simp [stage],full,?_⟩
    intro x hx y hy e
    rw [full] at hx hy
    by_cases old : heightIndex x ≤ i.val ∧ heightIndex y ≤ i.val
    · exact .inr (cover x ((mem x).mpr old.1) y ((mem y).mpr old.2) e)
    left
    cases e with
    | first | first' => simp [heightIndex] at old
    | back j | next j =>
      simp [heightIndex] at hx hy old
      have eq : i=j := by omega
      subst j; exact main _ (by simp [stage]) _ (by simp [stage])
    | ma j k | am j k | mb j k | bm j k =>
      simp [heightIndex] at hx hy old
      have eq : i=j := by omega
      subst j; exact leaf k _ (by simp [arm]) _ (by simp [arm])

theorem width (d : ℕ) : TreeDecomposition (G (d:=d)) 2 := by
  obtain ⟨Q,W,A,h,_,_,mem,cover⟩ := spine (Fin.last d)
  have e : W = univ := by
    ext x; rw [mem]; cases x <;> simp [heightIndex] <;> omega
  subst W
  exact ⟨Q,A,h,fun x y => cover x (mem_univ x) y (mem_univ y)⟩
#print axioms width
end BitScale.Chain

namespace BitScale.WidthThree
open Width Finset
open V
variable {d : ℕ}
noncomputable instance finiteGraph (d : ℕ) : Fintype (V d) :=
  Fintype.ofInjective (size (d:=d)).choose (size (d:=d)).choose_spec

abbrev Idx (d : ℕ) := Fin d ⊕ Fin (d+1)

def part : V d → Option (Idx d)
| A | B => none
| S i | T i => some (.inr i)
| V.X i | V.Y i | D i | s i | t i => some (.inl i)

def central (d : ℕ) : Finset (V d) := {A,B}

def bulk (i : Fin d) := ({A,B,V.X i,D i} : Finset (V d))
def wing (i : Fin d) := ({A,V.X i,D i,V.Y i} : Finset (V d))
def left (i : Fin d) := ({A,D i,s i}: Finset (V d))
def right (i : Fin d) := ({V.X i,D i,t i}: Finset (V d))

set_option maxHeartbeats 550000 in
theorem piece (z : Idx d) :
    ∃ Q W R, RootedBags 4 Q W R ∧ central d ⊆ Q ∧
     (∀ x, x ∈ W ↔ part x = none ∨ part x = some z) ∧
     ∀ x ∈ W, ∀ y ∈ W, G x y → R x y := by
  rcases z with i|i
  · have h := RootedBags.single (bulk i) card_le_four
    have a := h.attach (RootedBags.single (wing i) card_le_four) (Subset.refl _)
    have b := a.attach (RootedBags.single (left i) (card_le_three.trans (by decide))) (by
      rintro x hx
      apply mem_inter.mpr; refine ⟨?_,(mem_inter.mp hx).2⟩
      have q := (mem_inter.mp hx).2
      simp [left] at q
      rcases q with rfl|rfl|rfl <;> simp [bulk,wing] at hx ⊢)
    have c := b.attach (RootedBags.single (right i) (card_le_three.trans (by decide))) (by
      rintro x hx
      apply mem_inter.mpr;refine ⟨?_,(mem_inter.mp hx).2⟩
      have q := (mem_inter.mp hx).2
      simp [right] at q
      rcases q with rfl|rfl|rfl <;> simp [bulk,wing,left] at hx ⊢)
    refine ⟨_,_,_,c,?_,?_,?_⟩
    · intro x hx; simp [central] at hx; rcases hx with rfl|rfl <;> simp [bulk]
    · intro x; cases x <;> simp [bulk,wing,left,right,part]
    · intro x hx y hy e
      have main (x) (hx : x ∈ bulk i ∪ wing i ∪ left i ∪ right i) :
          part x = none ∨ part x = some (.inl i) := by
        cases x <;> simp [part,bulk,wing,left,right] at hx ⊢ <;> assumption
      have a1 := main x hx
      have a2 := main y hy
      clear h a b c hx hy main
      cases e <;> simp [part] at a1 a2
      all_goals subst_vars
      all_goals simp [bulk,wing,left,right]
  · let Q := ({A,B,S i,T i}:Finset (V d))
    refine ⟨_,_,_,RootedBags.single Q card_le_four,?_,?_,fun _ hx _ hy _ => ⟨hx,hy⟩⟩
    · intro x hx; simp [central] at hx; rcases hx with rfl|rfl <;> simp [Q]
    · intro x; cases x <;> simp [Q,part]

theorem assemble (l : Finset (Idx d)) :
    ∃ W R, RootedBags 4 (central d) W R ∧
      (∀ x, x ∈ W ↔ part x = none ∨ ∃ z ∈ l, part x = some z) ∧
      ∀ x ∈ W, ∀ y ∈ W, G x y → R x y := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    refine ⟨_,_,RootedBags.single (central d) (card_le_two.trans (by decide)),?_,
      fun _ hx _ hy _ => ⟨hx,hy⟩⟩
    intro x;cases x <;> simp [part,central]
  | @insert z l out ih =>
    obtain ⟨W,R,tree,mem,cover⟩ := ih
    obtain ⟨Q,U,H,block,sub,m,b⟩ := piece z
    have o : W ∩ U ⊆ central d ∩ Q := by
      intro x hx
      obtain ⟨g,f⟩ := mem_inter.mp hx
      rw [mem] at g
      rw [m] at f
      have u : part x = none := by
        rcases f with a|a
        · exact a
        rcases g with h|⟨j,hj,t⟩
        · exact h
        · exact (out ((Option.some.inj (t.symm.trans a)) ▸ hj)).elim
      have v : x ∈ central d := by
        cases x <;> simp [central,part] at u ⊢
      exact mem_inter.mpr ⟨v,sub v⟩
    refine ⟨_,_,tree.attach block o,?_,?_⟩
    · intro x
      simp only [mem_union,mem,m,Finset.exists_mem_insert]
      constructor
      · rintro ((e|e)|e|e)
        · exact .inl e
        · exact .inr (.inr e)
        · exact .inl e
        · exact .inr (.inl e)
      · rintro (e|e|e)
        · exact .inl (.inl e)
        · exact .inr (.inr e)
        · exact .inl (.inr e)
    intro x hx y hy e
    have rel : part x = none ∨ part y = none ∨ part x = part y := by
      cases e <;> simp [part]
    have g (x : V d) (h : part x = none) : x ∈ W ∧ x ∈ U :=
      ⟨(mem _).mpr (.inl h),(m _).mpr (.inl h)⟩
    have h : (x ∈ W ∧ y ∈ W) ∨ (x ∈ U ∧ y ∈ U) := by
      simp only [mem_union] at hx hy
      rcases rel with a|a|a
      · have := g x a;tauto
      · have := g y a;tauto
      · have same : x ∈ W ↔ y ∈ W := by rw [mem,mem,a]
        have same' : x ∈ U ↔ y ∈ U := by rw [m,m,a]
        tauto
    exact h.elim (fun k => .inl (cover x k.1 y k.2 e)) (fun k => .inr (b x k.1 y k.2 e))

theorem width (d : ℕ) : TreeDecomposition (G (d:=d)) 3 := by
  obtain ⟨W,R,h,m,cover⟩ := assemble (univ:Finset (Idx d))
  have u : W = univ := by
    ext x;rw [m]; cases e : part x <;> simp
  subst W
  exact ⟨_,_,h,fun x y => cover x (mem_univ x) y (mem_univ y)⟩
#print axioms width
end BitScale.WidthThree
