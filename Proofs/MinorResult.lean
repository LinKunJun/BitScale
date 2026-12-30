import MinorPhase
import StripRows

namespace BitScale.Minor
open Real Finset Strip
noncomputable section

def Drawing (q : ℕ) :=
  Function.Injective (xy (q:=q)) ∧
  (∀ x : Vertex q, (¬∃ y, graph q y x) ↔ x.1.val = 0) ∧
  (∀ x : Vertex q, (¬∃ y, graph q x y) ↔ x.1.val = 2*q+2) ∧
  (∀ x y, graph q x y → x.1.val < y.1.val) ∧
  (∀ x y, graph q x y → ∀ t, 0 < t → t < 1 →
      inside (draw x y t) q ∧ ∀ v : Vertex q, draw x y t ≠ xy v) ∧
  (∀ x y a b, graph q x y → graph q a b → ∀ t u, 0 < t → t < 1 → 0 < u → u < 1 →
      draw x y t = draw a b u → x = a ∧ y = b ∧ t = u)

theorem drawing (q : ℕ) : Drawing q :=
  ⟨xyInjective,sources,sinks,fun _ _ e => topo e,
    fun _ _ e t lo hi => ⟨interior e t lo hi,noVertex e t lo hi⟩,
    fun _ _ _ _ a b => noCross a b⟩

def target (c : ℝ) (n : ℕ) := exp (c*n*log n)

def LargeStrips :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ q : ℕ, ∃ perm : Equiv.Perm (Fin q),
    let n := Fintype.card (Vertex q)
    let m := Fintype.card (Twin q)
    N ≤ n ∧ N ≤ m ∧ Drawing q ∧
    (∀ e, 1 ≤ weight perm e ∧ weight perm e ≤ n) ∧
    (∀ x y, twinG q x y → (base x).1.val < (base y).1.val ∧
      1 ≤ twinW perm (x,y) ∧ twinW perm (x,y) ≤ m) ∧
    rowMinor perm ⌈c*n⌉₊ (target c n) ∧ tightMinor perm ⌈c*m⌉₊ (target c m)

theorem largeStripsOfPhase (P b : ℕ) (δ : ℝ) (hP : 0 < P) (hb : 1 < b)
    (hδ : 0 < δ) (phaseAvg : PhaseEstimate P b δ) : LargeStrips := by
  obtain ⟨a,pa,all⟩ := phaseToStrips P b δ hP hb hδ phaseAvg
  refine ⟨a/2560,by positivity,fun N => ?_⟩
  obtain ⟨q,qn,q4,perm,rows,big⟩ := all N
  have ct := twinCount q
  have cs := vertexCount q
  let n := Fintype.card (Vertex q)
  let m := Fintype.card (Twin q)
  have sq : 4*q ≤ q^2 := by nlinarith
  have ns : q+2 ≤ n ∧ n ≤ 10*q^2 := by unfold n; constructor <;> nlinarith
  have ms : q+1 ≤ m ∧ m ≤ 10*q^2 := by unfold m; constructor <;> nlinarith
  have bd (r : ℕ) (rp : 1 ≤ r) (rb : r ≤ 10*q^2) :
      ⌈a/2560 * r⌉₊ ≤ order a q ∧ target (a/2560) r ≤ exp (E a q) := by
    obtain ⟨u,v⟩ := magnitudes q4 pa r rp rb
    exact ⟨Nat.ceil_le.mpr u,exp_le_exp.mpr v⟩
  refine ⟨q,perm,show N ≤ n by omega,show N ≤ m by omega,drawing q,?_,?_,?_,?_⟩
  · intro e
    have h : 1 ≤ weight perm e ∧ weight perm e ≤ (q:ℤ)+2 := peak perm _
    exact ⟨h.1,h.2.trans (by exact_mod_cast ns.1)⟩
  · intro x y e
    have t := twinPeak perm e
    exact ⟨twinTopo e,t.1,t.2.trans (by exact_mod_cast ms.1)⟩
  · obtain ⟨ord,mag⟩ := bd n (by omega) ns.2
    obtain ⟨k,s,e,c,p,r,lo,w,x,y,z,v⟩ := rows
    exact ⟨k,s,e,c,p,r,ord.trans lo,w,x,y,z,mag.trans v⟩
  · obtain ⟨ord,mag⟩ := bd m (by omega) ms.2
    obtain ⟨k,s,e,c,p,r,lo,w,x,y,z,v⟩ := twinTransfer perm (k:=order a q) (E:=exp (E a q)) big
    exact ⟨k,s,e,c,p,r,ord.trans lo,w,x,y,z,mag.trans v⟩
#print axioms largeStripsOfPhase
end
end BitScale.Minor
