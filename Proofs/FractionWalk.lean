import FractionBudget
namespace BitScale.Fraction
open KleinSwap
variable {V : Type} {G : V → V → Prop} {w : Edge V → ℤ}

structure Dist (G : V → V → Prop) (w : Edge V → ℤ) where
  d : V → V → ℤ
  admissible : ∀ s, Admissible G w (d s)
  tight : ∀ {s t p}, Optimal G w s t p → Tight w (d s) p
  origin : ∀ s, d s s = 0

theorem hasDist [Fintype V] (pos : ∀ i j, G i j → 0 < w (i,j)) :
    Nonempty (Dist G w) := by
  classical
  choose d adm att using fun s => distancePotential Finset.univ.toList (by simp) pos s
  let z := fun s v => d s v - d s s
  refine ⟨⟨z,?_,?_,?_⟩⟩
  · intro s u v h
    unfold z; linarith [adm s u v h]
  · intro s t p h a ha
    have t := ((optimal_iff (adm s) (att s t p h.1)).mp h).2 a ha
    unfold z; omega
  · intro s; unfold z; omega

theorem posWalk (pos : ∀ i j, G i j → 0 < w (i,j))
    {x y p} (h : Walk G x y p) : 0 ≤ cost w p ∧ (x ≠ y → 1 ≤ cost w p) := by
  induction h with
  | nil => simp [cost]
  | @step x y z p e _ ih =>
    have a := pos x y e
    have b : cost w ((x,y)::p) = w (x,y)+cost w p := by simp [cost]
    omega

theorem Dist.bound [Fintype V] (d : Dist G w) {peak : ℤ}
    (pos : ∀ i j, G i j → 0 < w (i,j)) (up : ∀ i j, G i j → w (i,j) ≤ peak)
    {s t : V} (arc : G s t) (ne : s ≠ t) : 1 ≤ d.d s t ∧ d.d s t ≤ peak := by
  obtain ⟨q,h⟩ := existsOptimal Finset.univ.toList (by simp) pos (Walk.step arc (.nil _))
  have eq := (telescope (d.admissible s) h.1).2.mpr (d.tight h)
  have l := (posWalk pos h.1).2 ne
  have u := d.admissible s s t arc
  rw [d.origin] at eq u
  have := up s t arc
  omega

def wins (G : V → V → Prop) (w : Edge V → ℤ) (s u t : V) :=
  Optimal G w s t (Two s u t)

theorem Dist.fee (d : Dist G w) {s u t} (h : wins G w s u t) :
    d.d s t = d.d s u + w (u,t) := d.tight h (u,t) (by simp [Two])

theorem last (s u t : V) (h : wins G w s u t) : G u t := by
  have g := h.1
  cases g with
  | step _ tail => cases tail with | step e _ => exact e

def equalSink (G : V → V → Prop) (w : Edge V → ℤ) (s z u v : V) :=
  ∃ t, wins G w s u t ∧ wins G w s v t ∧ wins G w z u t ∧ wins G w z v t

theorem Dist.force (d : Dist G w) {s z u v} (h : equalSink G w s z u v) :
    Tied (d.d s u) (d.d s v) (d.d z u) (d.d z v) := by
  obtain ⟨t,a,b,c,e⟩ := h
  exact ⟨w (u,t), w (v,t), (d.fee b).symm.trans (d.fee a), (d.fee c).symm.trans (d.fee e)⟩

structure Roots (V : Type) where
  A : V
  B : V
  C : V
structure RowNodes (V : Type) where
  o : V
  l : V
  r : V
  z : V
structure ColNodes (V : Type) where
  o : V
  v : V
  e : V
  f : V
  g : V
variable (d : Dist G w)
def atV (d : Dist G w) (r : Roots V) (x : V) : Entry := ⟨d.d r.A x,d.d r.B x,d.d r.C x⟩
def asRow (d : Dist G w) (r : Roots V) (t : RowNodes V) : Row :=
  ⟨atV d r t.o,atV d r t.l,atV d r t.r,atV d r t.z⟩
def asInterface (d : Dist G w) (r : Roots V) (t : RowNodes V) : Interface :=
  ⟨atV d r t.o,atV d r t.l,atV d r t.r⟩
def asCell (d : Dist G w) (r : Roots V) (t : ColNodes V) : Cell :=
  ⟨atV d r t.o,atV d r t.v,atV d r t.e,atV d r t.f,atV d r t.g⟩

def compareSink (G : V → V → Prop) (w : Edge V → ℤ) (r : Roots V) (u v : V) :=
  ∃ t, wins G w r.A u t ∧ wins G w r.C v t

theorem forceCompare {r : Roots V} {u v} (h : compareSink G w r u v) :
    compare (atV d r u) (atV d r v) := by
  obtain ⟨t,a,c⟩ := h
  exact ⟨w (u,t),w (v,t),(d.fee a).symm.le.trans (d.admissible r.A v t (last _ _ _ c)),
    (d.fee c).symm.le.trans (d.admissible r.C u t (last _ _ _ a))⟩

def rowRequests (G : V → V → Prop) (w : Edge V → ℤ) (r : Roots V) (t : RowNodes V) :=
  wins G w r.A t.o t.l ∧ wins G w r.C t.l t.o ∧ equalSink G w r.B r.C t.z t.o ∧
    (∀ v, v = t.o ∨ v = t.r → G r.A v ∧ r.A ≠ v ∧ G r.C v ∧ r.C ≠ v)

theorem forceRow [Fintype V] {peak : ℤ}
    (pos : ∀ i j, G i j → 0 < w (i,j)) (up : ∀ i j, G i j → w (i,j) ≤ peak)
    {r : Roots V} {t : RowNodes V} (h : rowRequests G w r t) :
    totalRow (asRow d r t) peak := by
  obtain ⟨a,c,g,u⟩ := h
  have bounded (v : V) (h : v = t.o ∨ v = t.r) : Bounded peak (atV d r v) := by
    obtain ⟨m,ne,n,nf⟩ := u v h
    have l := d.bound pos up m ne
    have b := d.bound pos up n nf
    exact ⟨l.1,l.2,b.1,b.2⟩
  exact ⟨⟨w (t.o,t.l),w (t.l,t.o),pos _ _ (last _ _ _ a),pos _ _ (last _ _ _ c),
    d.fee a,d.fee c⟩,d.force g,bounded _ (.inr rfl),bounded _ (.inl rfl)⟩

def cellRequests (G : V → V → Prop) (w : Edge V → ℤ) (r : Roots V)
    (t : RowNodes V) (u : ColNodes V) :=
  equalSink G w r.A r.B u.v u.o ∧ equalSink G w r.A r.C u.e u.v ∧
  equalSink G w r.B r.C u.e u.o ∧ equalSink G w r.A r.B u.f u.e ∧
  equalSink G w r.B r.C u.f u.v ∧ equalSink G w r.A r.C u.g u.f ∧
  equalSink G w r.B r.C u.g u.o ∧ equalSink G w r.A r.B u.o t.o ∧
  equalSink G w r.A r.C u.o t.o ∧ compareSink G w r t.l u.v ∧ compareSink G w r u.v t.r

theorem forceCell {r : Roots V} {t : RowNodes V} {u : ColNodes V}
    (h : cellRequests G w r t u) : completed (asRow d r t) (asCell d r u) := by
  obtain ⟨a,b,c,e,f,g,i,j,k,l,m⟩ := h
  exact ⟨⟨d.force a,d.force b,d.force c,d.force e,d.force f,d.force g,d.force i⟩,
    d.force j,d.force k,forceCompare d l,forceCompare d m⟩

def syncRequests (G : V → V → Prop) (w : Edge V → ℤ) (r a : Roots V)
    (t : RowNodes V) (z b : V) :=
  equalSink G w r.A a.A t.o t.l ∧ equalSink G w r.C a.C t.o t.l ∧
  equalSink G w a.B a.C z t.o ∧ equalSink G w r.A a.A t.o t.r ∧
  equalSink G w r.C a.B t.o t.r ∧ equalSink G w a.A a.C b t.o

theorem forceSync {r a : Roots V} {t : RowNodes V} {z b : V}
    (h : syncRequests G w r a t z b) :
    synced (asRow d r t) (asInterface d a t) (atV d a z) (atV d a b) := by
  obtain ⟨f,g,i,j,k,l⟩ := h
  exact ⟨d.force f,d.force g,d.force i,d.force j,d.force k,d.force l⟩

def segment (G : V → V → Prop) (w : Edge V → ℤ) (s x y : V) (p : Route V) :=
  Walk G x y p ∧ ∃ a b t, Optimal G w s t (a ++ p ++ b)

theorem feeAlong {s x y p} (h : segment G w s x y p) :
    d.d s y = d.d s x + cost w p := by
  obtain ⟨hx,a,b,t,ok⟩ := h
  exact (telescope (d.admissible s) hx).2.mpr
    (fun i m => d.tight ok i (by simp [m]))

def crossRequests (G : V → V → Prop) (w : Edge V → ℤ) (r : Roots V) (g v z : V) :=
  ∃ x p q e, segment G w r.A g x p ∧ segment G w r.B g x p ∧
    segment G w r.A v x q ∧ segment G w r.C v x q ∧ segment G w r.B z x e

theorem forceCross {r : Roots V} {g v z : V} (h : crossRequests G w r g v z) :
    cross (atV d r g) (atV d r v) (atV d r z) := by
  obtain ⟨x,p,q,e,a,b,c,f,u⟩ := h
  exact ⟨atV d r x,cost w p,cost w q,cost w e,feeAlong d a,feeAlong d b,
    feeAlong d c,feeAlong d f,feeAlong d u,(telescope (d.admissible r.C) u.1).1⟩

def outerRequests (G : V → V → Prop) (w : Edge V → ℤ) (a b : Roots V) (x y : RowNodes V) :=
  ∃ u z t, syncRequests G w a u x z t ∧ syncRequests G w b u y z t ∧ crossRequests G w u x.r y.l z

theorem forceOuter {a b : Roots V} {x y : RowNodes V} (h : outerRequests G w a b x y) :
    forward (asRow d a x) (asRow d b y) := by
  obtain ⟨u,z,t,i,j,m⟩ := h
  exact ⟨asInterface d u x,asInterface d u y,atV d u z,atV d u t,
    forceSync d i,forceSync d j,forceCross d m⟩
#print axioms forceOuter
#print axioms forceCell
#print axioms forceRow
end BitScale.Fraction

namespace BitScale.Fraction
open KleinSwap Finset
variable {V A D R C E F : Type} [Fintype V] [Fintype A] [Fintype D] [Fintype R]
  [Fintype C] [Fintype E] [Fintype F] [Nonempty A] [Nonempty R] [Nonempty C]
  [Nonempty E] [Nonempty F]
variable {G : V → V → Prop} {w : Edge V → ℤ}

theorem localFailure
    (bad : Label A D R C → Bool) (p : Label A D R C → ℝ)
    (r : ℝ) (d : ℕ) (rp : 0 < r)
    (pr : ∀ a i, p (.inl (a,i)) = 1 / (r * Fintype.card R))
    (pc : ∀ a i j, p (.inr (a,i,j)) = 1 / (r * Fintype.card R * Fintype.card C))
    {P : Box R E} {Q : Box C F} (SR : Strong P d) (SC : Strong Q d)
    (roots : R → Roots V) (s : R → RowNodes V) (a : R → C → ColNodes V)
    (rk : ∀ i, i ∉ missRows bad → rowRequests G w (roots i) (s i))
    (cl : ∀ i, i ∉ missRows bad → ∀ j, j ∉ missCells bad i →
      cellRequests G w (roots i) (s i) (a i j))
    (inside : ∀ i, i ∉ missRows bad → ∀ j k, j ∉ missCells bad i → k ∉ missCells bad i → Q.adj j k →
      crossRequests G w (roots i) (a i j).g (a i k).v (s i).z)
    (outside : ∀ i j, i ∉ missRows bad → j ∉ missRows bad → P.adj i j →
      outerRequests G w (roots i) (roots j) (s i) (s j))
    (b : ℕ) (exponent : b*(8^d)^2 ≤ Fintype.card R * (Fintype.card C - 8^d))
    (fit : Fits G w b) :
    1 / (((4:ℝ)*32^d)^2 * r) < ∑ i ∈ univ.filter (fun i => bad i = true), p i := by
  have pos : ∀ i j, G i j → 0 < w (i,j) := fun i j h => (fit i j h).1
  have up : ∀ i j, G i j → w (i,j) ≤ 2^b-1 := by intro i j h;have := (fit i j h).2;omega
  obtain ⟨t⟩ := hasDist pos
  exact failedMass bad p r d rp pr pc SR SC
    (fun i => asRow t (roots i) (s i)) (fun i j => asCell t (roots i) (a i j)) (2^b-1)
    (fun i h => forceRow t pos up (rk i h))
    (fun i h j m => forceCell t (cl i h j m))
    (fun i h j k m n o => forceCross t (inside i h j k m n o))
    (fun i j h l o => forceOuter t (outside i j h l o))
    b exponent (by omega)

#print axioms localFailure
end BitScale.Fraction
