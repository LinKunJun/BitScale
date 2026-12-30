import ProjectedConcat
namespace BitScale.Projected
open Finset KleinSwap BitScale
variable {G V : Type} [AddCommGroup G]

abbrev Site (V : Type) := ℕ × ℤ × V

structure System (G V : Type) [AddCommGroup G] where
  F : ℤ → ℤ → ℕ → Frame G
  L : ℤ → ℤ → ℕ → G → V
  E : ℤ → ℤ → ℕ → G → V
  D : ℕ → ℤ → V → V → Prop
  w : ℕ → ℤ → Edge V → ℤ

namespace System
variable (S : System G V)

inductive graph : Site V → Site V → Prop
 | flat (i k x y) : S.D i k x y → graph (i,k,x) (i,k,y)
 | jump (i k l x y) : HasBridge S.F S.L S.E i k l x y → graph (i,k,x) (i+1,l,y)

def price (C : ℤ) (R : ℕ) (e : Edge (Site V)) : ℤ :=
  if e.1.1=e.2.1 then S.w e.1.1 e.1.2.1 (e.1.2.2,e.2.2.2)
  else ((R:ℤ)*C+1)*(1+(e.2.2.1-e.1.2.1)^2)

structure Trace (a : ℤ) (x : V) (k : ℕ) (l : ℤ) (y : V)
    (h : ℕ → ℤ) (X Y : ℕ → V) (P : ℕ → Route V) : Prop where
  h₀ : h 0 = a
  first : X 0 = x
  finish : h k = l
  last : Y k = y
  localWalk : ∀ i ≤ k, Walk (S.D i (h i)) (X i) (Y i) (P i)
  bridges : ∀ i < k, HasBridge S.F S.L S.E i (h i) (h (i+1)) (Y i) (X (i+1))

def bill (C : ℤ) (R k : ℕ) (h : ℕ → ℤ) (P : ℕ → Route V) :=
  (∑ i ∈ range (k+1), cost (S.w i (h i)) (P i)) +
  ((R:ℤ)*C+1)*(∑ i ∈ range k, (1+(h (i+1)-h i)^2))

theorem splitLast {a z : Site V} {p} {e}
    (path : Walk S.graph a z (p++[e])) : Walk S.graph a e.1 p ∧ S.graph e.1 z ∧ z=e.2 := by
  obtain ⟨m,h,k⟩ := path.split
  cases k with | step ed nil => cases nil;exact ⟨h,ed,rfl⟩

theorem decompose (a : ℤ) (x : V) (C : ℤ) (R : ℕ) (endpt : Site V) (p)
    (w : Walk S.graph (0,a,x) endpt p) :
    ∃ h X Y P, S.Trace a x endpt.1 endpt.2.1 endpt.2.2 h X Y P ∧
      cost (S.price C R) p = S.bill C R endpt.1 h P := by
  classical
  induction p using List.reverseRecOn generalizing endpt with
  | nil =>
    cases w
    exact ⟨fun _ => a,fun _ => x,fun _ => x,fun _ => [],
      ⟨rfl,rfl,rfl,rfl,fun _ _ => .nil _,by simp⟩,by simp [bill,cost]⟩
  | append_singleton p e ih =>
    obtain ⟨b,c,ee⟩ := S.splitLast w
    subst endpt
    obtain ⟨q,r⟩ := e
    change S.graph q r at c
    obtain ⟨h,X,Y,P,tr,eq⟩ := ih q b
    rw [cost_join,eq]
    cases c with
    | flat k l y z g =>
      change S.Trace a x k l y h X Y P at tr
      let P' := Function.update P k (P k ++ [(y,z)])
      let Y' := Function.update Y k z
      refine ⟨h,X,Y',P',⟨tr.h₀,tr.first,tr.finish,by simp [Y'],?_,?_⟩,?_⟩
      · intro i hi
        change i ≤ k at hi
        by_cases e : i = k
        · subst i
          have orig := tr.localWalk k le_rfl
          rw [tr.last] at orig
          rw [tr.finish] at orig ⊢
          simpa [Y',P'] using orig.join (.step g (.nil z))
        · simpa [Y',P',e] using tr.localWalk i hi
      · intro i hi
        change i < k at hi
        simpa [Y',hi.ne] using tr.bridges i hi
      · change S.bill C R k h P + _ = S.bill C R k h P'
        have prefixEq : ∑ i ∈ range k, cost (S.w i (h i)) (P' i) =
            ∑ i ∈ range k, cost (S.w i (h i)) (P i) := by
          apply sum_congr rfl;intro i hi
          simp [P',(mem_range.mp hi).ne]
        unfold bill
        rw [sum_range_succ,sum_range_succ (fun i => cost (S.w i (h i)) (P' i)),prefixEq,
          show P' k = P k ++ [(y,z)] from Function.update_self _ _ _,tr.finish,cost_join]
        simp [cost,price]; ring
    | jump k l m y z g =>
      change S.Trace a x k l y h X Y P at tr
      let P' := Function.update P (k+1) []
      let h' := Function.update h (k+1) m
      let X' := Function.update X (k+1) z
      let Y' := Function.update Y (k+1) z
      refine ⟨h',X',Y',P',⟨by simp [h',tr.h₀],by simp [X',tr.first],
        by simp [h'],by simp [Y'],?_,?_⟩,?_⟩
      · intro i hi
        change i ≤ k+1 at hi
        by_cases e : i = k+1
        · subst i
          simp [P',X',Y',h']
          exact .nil _
        · simpa [P',X',Y',h',e] using tr.localWalk i (by omega)
      · intro i hi
        change i < k+1 at hi
        by_cases e : i = k
        · subst i
          simpa [h',X',Y',tr.last,tr.finish] using g
        · have ne : i+1 ≠ k+1 := by omega
          simpa [h',X',Y',ne,hi.ne,e] using tr.bridges i (by omega)
      · change S.bill C R k h P + _ = S.bill C R (k+1) h' P'
        have terms : ∑ i ∈ range (k+1), cost (S.w i (h' i)) (P' i) =
            ∑ i ∈ range (k+1), cost (S.w i (h i)) (P i) := by
          apply sum_congr rfl;intro i hi
          simp [P',h',(mem_range.mp hi).ne]
        have jumps : ∑ i ∈ range k, (1+(h' (i+1)-h' i)^2) =
            ∑ i ∈ range k, (1+(h (i+1)-h i)^2) := by
          apply sum_congr rfl;intro i hi
          have le := mem_range.mp hi
          have ne : i+1 ≠ k+1 := by omega
          have nn : i ≠ k+1 := by omega
          simp [h',ne,nn,le.ne]
        unfold bill
        rw [sum_range_succ (fun i => cost (S.w i (h' i)) (P' i)),
          sum_range_succ (fun i => 1+(h' (i+1)-h' i)^2),terms,jumps]
        simp [h',P',tr.finish,cost,price];ring
#print axioms decompose
end System
end BitScale.Projected

namespace BitScale.Projected.System
open Finset KleinSwap BitScale
variable {G V : Type} [AddCommGroup G] (S : System G V)
def up (i : ℕ) (k : ℤ) (x : V) : Site V := (i,k,x)
def embed (i : ℕ) (k : ℤ) (p : Route V) : Route (Site V) :=
  p.map fun e => (up i k e.1,up i k e.2)

theorem embedWalk (i : ℕ) (k : ℤ) {p} {x y : V} (h : Walk (S.D i k) x y p) :
    Walk S.graph (up i k x) (up i k y) (embed i k p) := by
  induction h with
  | nil => exact .nil _
  | step e _ ih => exact .step (.flat _ _ _ _ e) ih

theorem embedCost (C : ℤ) (R i : ℕ) (k : ℤ) (p : Route V) :
    cost (S.price C R) (embed i k p) = cost (S.w i k) p := by
  simp [embed,price,cost,up,List.map_map,Function.comp_def]

theorem assemble (C : ℤ) (R k : ℕ) (h : ℕ → ℤ) (X Y : ℕ → V) (P : ℕ → Route V)
    (parts : ∀ i ≤ k, Walk (S.D i (h i)) (X i) (Y i) (P i))
    (links : ∀ i < k, HasBridge S.F S.L S.E i (h i) (h (i+1)) (Y i) (X (i+1))) :
    ∃ p, Walk S.graph (0,h 0,X 0) (k,h k,Y k) p ∧
      cost (S.price C R) p = S.bill C R k h P := by
  induction k with
  | zero =>
    refine ⟨_,S.embedWalk 0 _ (parts 0 le_rfl),?_⟩
    rw [S.embedCost];simp [bill]
  | succ k ih =>
    obtain ⟨p,hp,costP⟩ := ih (fun i hi => parts i (by omega)) (fun i hi => links i (by omega))
    have next := S.embedWalk (k+1) _ (parts (k+1) le_rfl)
    refine ⟨_,hp.join (.step (.jump _ _ _ _ _ (links k (Nat.lt_succ_self k))) next),?_⟩
    rw [cost_join,costP]
    have add (a : Edge (Site V)) (p) :
        cost (S.price C R) (a :: p) = S.price C R a + cost (S.price C R) p := by simp [cost]
    rw [add,S.embedCost]
    unfold bill
    rw [sum_range_succ (fun i => cost (S.w i (h i)) (P i)) (k+1),
      sum_range_succ (fun i => 1+(h (i+1)-h i)^2) k]
    simp [price];ring

variable {A : G → Prop}

theorem localNonneg (pos : ∀ i h x y, S.D i h x y → 0 < S.w i h (x,y))
    {i h x y p} (walk : Walk (S.D i h) x y p) :
    0 ≤ cost (S.w i h) p := by
  induction walk with
  | nil => simp [cost]
  | step e _ ih => exact add_nonneg (pos i h _ _ e).le ih

theorem concatenation (R : ℕ) (rig : Rigid A (2*(R+1)))
    (α σ : G) (active : A σ) (a lam : ℤ)
    (perm : ∀ i < R+1, preserves (S.F a lam i) A)
    (P : ℕ → Route V) (C : ℤ) (pc : 0 ≤ C)
    (pos : ∀ i h x y, S.D i h x y → 0 < S.w i h (x,y))
    (chosen : ∀ i < R+1, Optimal (S.D i (a+lam*i)) (S.w i (a+lam*i))
      (S.L a lam i (entry (S.F a lam i) (track α σ i)))
      (S.E a lam i (output (S.F a lam i) (track α σ (i+1)))) (P i))
    (cap : ∀ i < R+1, cost (S.w i (a+lam*i)) (P i) ≤ C)
    (project : ∀ i < R+1, ∀ u v q,
      Walk (S.D i (a+lam*i)) (S.L a lam i (entry (S.F a lam i) u))
        (S.E a lam i (output (S.F a lam i) v)) q →
      ∃ x y, A x ∧ A y ∧ output (S.F a lam i) v = entry (S.F a lam i) u + x + y) :
    ∃ p, Optimal S.graph (S.price C (R+1))
      (0,a,S.L a lam 0 (entry (S.F a lam 0) α))
      (R,a+lam*R,S.E a lam R (output (S.F a lam R) (track α σ (R+1)))) p ∧
      cost (S.price C (R+1)) p = (∑ i ∈ range (R+1), cost (S.w i (a+lam*i)) (P i)) +
        BridgeBill C (R+1) (fun _ => lam) := by
  let h := fun i : ℕ => a+lam*i
  let X := fun i => S.L a lam i (entry (S.F a lam i) (track α σ i))
  let Y := fun i => S.E a lam i (output (S.F a lam i) (track α σ (i+1)))
  have links (i : ℕ) (_ : i < R) :
      HasBridge S.F S.L S.E i (h i) (h (i+1)) (Y i) (X (i+1)) :=
    ⟨a,lam,track α σ (i+1),rfl,rfl,rfl,rfl⟩
  obtain ⟨p,hp,eq⟩ := S.assemble C (R+1) R h X Y P (fun i hi => (chosen i (by omega)).1) links
  have base : h 0 = a := by simp [h]
  have init : X 0 = S.L a lam 0 (entry (S.F a lam 0) α) := by simp [X,track]
  rw [base,init] at hp
  have delta (i : ℕ) : h (i+1)-h i = lam := by simp [h]; ring
  have cp : cost (S.price C (R+1)) p = (∑ i ∈ range (R+1), cost (S.w i (a+lam*i)) (P i)) +
      BridgeBill C (R+1) (fun _ => lam) := by
    rw [eq]; unfold bill BridgeBill
    simp only [delta,Nat.add_sub_cancel]
    rfl
  refine ⟨p,⟨hp,?_⟩,cp⟩
  intro q hq
  obtain ⟨t,A₁,A₂,Q,tr,eq'⟩ := S.decompose a _ C (R+1) _ q hq
  rw [cp,eq']
  refine bridgeMinimum S.F S.L S.E rig (by omega : 0 < R+1) α σ active a lam perm S.D S.w
    P Q C pc chosen cap t tr.h₀ tr.finish A₁ A₂ tr.first tr.last tr.bridges
    (fun i hi => tr.localWalk i (by omega))
    (fun i hi => S.localNonneg pos (tr.localWalk i (by omega)))
    (fun i hi u v => project i hi u v (Q i))

#print axioms concatenation
end BitScale.Projected.System
