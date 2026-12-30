import SamplingHost
namespace BitScale.Projected.System
open Finset KleinSwap BitScale Sampling
variable {G V : Type} [AddCommGroup G] (S : System G V)

def Within (h : ℕ → ℤ) (k : ℕ) (a : Site V) := a.1 ≤ k ∧ a.2.1 = h a.1
def Safe (h : ℕ → ℤ) (k : ℕ) (p : Route (Site V)) :=
  ∀ e ∈ p, Within h k e.1 ∧ Within h k e.2

theorem safeEmbed (h : ℕ → ℤ) (i : ℕ) (p : Route V) : Safe h i (embed i (h i) p) := by
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  exact ⟨⟨le_rfl,rfl⟩,⟨le_rfl,rfl⟩⟩

theorem assembleCert (C : ℤ) (R k : ℕ) (h : ℕ → ℤ) (X Y : ℕ → V) (P : ℕ → Route V)
    (parts : ∀ i ≤ k, Walk (S.D i (h i)) (X i) (Y i) (P i))
    (links : ∀ i < k, HasBridge S.F S.L S.E i (h i) (h (i+1)) (Y i) (X (i+1))) :
    ∃ p, Walk S.graph (0,h 0,X 0) (k,h k,Y k) p ∧
      cost (S.price C R) p = S.bill C R k h P ∧ Safe h k p ∧
      ∀ i ≤ k, LocalCopy (S.D i (h i)) S.graph (up i (h i)) ⟨X i,Y i,P i⟩
        ⟨(0,h 0,X 0),(k,h k,Y k),p⟩ := by
  induction k with
  | zero =>
    refine ⟨_,S.embedWalk 0 _ (parts 0 le_rfl),?_,safeEmbed h 0 _,?_⟩
    · rw [S.embedCost];simp [bill]
    · intro i hi
      have e : i = 0 := by omega
      subst i
      exact ⟨parts 0 le_rfl,[],[],.nil _,.nil _,by simp [embed]⟩
  | succ k ih =>
    obtain ⟨p,hp,costP,box,copies⟩ := ih (fun i hi => parts i (by omega)) (fun i hi => links i (by omega))
    have next := S.embedWalk (k+1) _ (parts (k+1) le_rfl)
    let e : Edge (Site V) := ((k,h k,Y k),(k+1,h (k+1),X (k+1)))
    have jump : S.graph e.1 e.2 := .jump _ _ _ _ _ (links k (Nat.lt_succ_self k))
    have last : Walk S.graph (k,h k,Y k) (k+1,h (k+1),Y (k+1))
        (e :: embed (k+1) (h (k+1)) (P (k+1))) := .step jump next
    refine ⟨_,hp.join last,?_,?_,?_⟩
    · rw [cost_join,costP]
      have add (a : Edge (Site V)) (p) :
          cost (S.price C R) (a :: p) = S.price C R a + cost (S.price C R) p := by simp [cost]
      rw [add,S.embedCost]
      unfold bill
      rw [sum_range_succ (fun i => cost (S.w i (h i)) (P i)) (k+1),
        sum_range_succ (fun i => 1+(h (i+1)-h i)^2) k]
      simp [price,e];ring
    · intro a ha
      rcases List.mem_append.mp ha with z|z
      · obtain ⟨l,r⟩ := box a z
        exact ⟨⟨l.1.trans (Nat.le_succ _),l.2⟩,⟨r.1.trans (Nat.le_succ _),r.2⟩⟩
      · rcases List.mem_cons.mp z with rfl|z
        · exact ⟨⟨Nat.le_succ _,rfl⟩,⟨le_rfl,rfl⟩⟩
        · exact safeEmbed h _ _ a z
    · intro i hi
      by_cases eq : i = k+1
      · subst i
        refine ⟨parts _ le_rfl,p++[e],[],hp.join (.step jump (.nil _)),.nil _,?_⟩
        simp [embed]
      · obtain ⟨t,l,r,a,b,q⟩ := copies i (by omega)
        refine ⟨t,l,_,a,b.join last,?_⟩
        dsimp only at q ⊢
        rw [q];simp only [List.append_assoc]

variable {A : G → Prop}
theorem concatCert (R : ℕ) (rig : Rigid A (2*(R+1)))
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
        BridgeBill C (R+1) (fun _ => lam) ∧ Safe (fun i => a+lam*i) R p ∧
      ∀ i ≤ R, LocalCopy (S.D i (a+lam*i)) S.graph (up i (a+lam*i))
        ⟨S.L a lam i (entry (S.F a lam i) (track α σ i)),
          S.E a lam i (output (S.F a lam i) (track α σ (i+1))),P i⟩
        ⟨(0,a,S.L a lam 0 (entry (S.F a lam 0) α)),
          (R,a+lam*R,S.E a lam R (output (S.F a lam R) (track α σ (R+1)))),p⟩ := by
  let h := fun i : ℕ => a+lam*i
  let X := fun i => S.L a lam i (entry (S.F a lam i) (track α σ i))
  let Y := fun i => S.E a lam i (output (S.F a lam i) (track α σ (i+1)))
  have links (i : ℕ) (_ : i < R) :
      HasBridge S.F S.L S.E i (h i) (h (i+1)) (Y i) (X (i+1)) :=
    ⟨a,lam,track α σ (i+1),rfl,rfl,rfl,rfl⟩
  obtain ⟨p,hp,eq,box,copies⟩ := S.assembleCert C (R+1) R h X Y P (fun i hi => (chosen i (by omega)).1) links
  have base : h 0 = a := by simp [h]
  have init : X 0 = S.L a lam 0 (entry (S.F a lam 0) α) := by simp [X,track]
  rw [base,init] at hp copies
  have delta (i : ℕ) : h (i+1)-h i = lam := by simp [h]; ring
  have cp : cost (S.price C (R+1)) p = (∑ i ∈ range (R+1), cost (S.w i (a+lam*i)) (P i)) +
      BridgeBill C (R+1) (fun _ => lam) := by
    rw [eq]; unfold bill BridgeBill
    simp only [delta,Nat.add_sub_cancel]
    rfl
  refine ⟨p,⟨hp,?_⟩,cp,box,copies⟩
  intro q hq
  obtain ⟨t,A₁,A₂,Q,tr,eq'⟩ := S.decompose a _ C (R+1) _ q hq
  rw [cp,eq']
  refine bridgeMinimum S.F S.L S.E rig (by omega : 0 < R+1) α σ active a lam perm S.D S.w
    P Q C pc chosen cap t tr.h₀ tr.finish A₁ A₂ tr.first tr.last tr.bridges
    (fun i hi => tr.localWalk i (by omega))
    (fun i hi => S.localNonneg pos (tr.localWalk i (by omega)))
    (fun i hi u v => project i hi u v (Q i))

#print axioms concatCert
end BitScale.Projected.System
