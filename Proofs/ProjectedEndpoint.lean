import Projected

namespace BitScale.Projected
open KleinSwap
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {A : G → Prop} {K : ℕ}

/-- Put the hidden axis last; the other coordinates are in G. The
coordinates omitted by projection are the two entries of type H. -/
abbrev Index (G H : Type) := G × H

def exitKey (i s : Index G H) := (i.1+s.1+s.1,i.2,s.2)

theorem keySameRow (rig : Rigid A K) (hk : 2 ≤ K)
    {i s t : Index G H} (hs : A s.1) (ht : A t.1)
    (key : exitKey i s = exitKey i t) : s = t := by
  obtain ⟨a,b⟩ := Prod.mk.inj key
  rw [add_assoc,add_assoc] at a
  exact Prod.ext (pair_rigid rig hk hs hs ht (add_left_cancel a)).1 (Prod.mk.inj b).2

theorem keySameColumn {i k s t : Index G H} (col : i+s = k+t)
    (key : exitKey i s = exitKey k t) : i=k ∧ s=t := by
  have h := congrArg Prod.fst col
  change i.1+s.1 = k.1+t.1 at h
  obtain ⟨a,b⟩ := Prod.mk.inj key
  rw [h] at a
  have eq := Prod.ext (add_left_cancel a) (Prod.mk.inj b).2
  subst t; exact ⟨add_right_cancel col,rfl⟩

/-- Projected graph retaining each physical column and both indices at a
crossing. A chain end has the same projected position as its signal.
We even allow arbitrary re-routing between crossings on the chosen axis. -/
inductive Node (G H : Type)
 | root (i : Index G H)
 | priv (i : Index G H)
 | signal (j : Index G H)
 | junction (u v : Index G H)
 | last (j : Index G H)
 | sink (k : G × H × H)

open Node

inductive Arc (A : G → Prop) : Node G H → Node G H → Prop
 | enter (i) : Arc A (root i) (priv i)
 | localLoop (i) : Arc A (priv i) (priv i)
 | direct (i s : Index G H) : A s.1 → Arc A (root i) (signal (i+s))
 | detour (i s : Index G H) : A s.1 → Arc A (priv i) (signal (i+s))
 | firstG (u v : Index G H) : u.1 = v.1 → Arc A (signal u) (junction u v)
 | firstV (u v : Index G H) : u.1 = v.1 → Arc A (signal v) (junction u v)
 | switch (u v x y : Index G H) : u.1 = x.1 → x.1 = y.1 → Arc A (junction u v) (junction x y)
 | finishG (u v) : Arc A (junction u v) (last u)
 | finishV (u v) : Arc A (junction u v) (last v)
 | emptyChain (j) : Arc A (signal j) (last j)
 | rowExit (i s : Index G H) : A s.1 → Arc A (priv i) (sink (exitKey i s))
 | cellExit (i s : Index G H) : A s.1 → Arc A (signal (i+s)) (sink (exitKey i s))
 | chainExit (i s : Index G H) : A s.1 → Arc A (last (i+s)) (sink (exitKey i s))

def Inv (A : G → Prop) (i : Index G H) : Node G H → Prop
 | root k | priv k => i = k
 | signal j | last j => A (j.1 - i.1)
 | junction u v => A (u.1 - i.1) ∧ u.1 = v.1
 | sink key => ∃ a b, A a ∧ A b ∧ key.1 = i.1 + a + b

theorem exitDisp (i k t : Index G H) (act : A t.1) (reach : A (k.1+t.1-i.1)) :
    Inv A i (sink (exitKey k t)) := by
  refine ⟨_,_,reach,act,?_⟩
  simp [exitKey]

theorem invariant (i : Index G H) {x y : Node G H} (e : Arc A x y)
    (h : Inv A i x) : Inv A i y := by
  cases e with
  | enter => exact h
  | localLoop => exact h
  | direct k s a | detour k s a =>
    change i=k at h
    subst k; simpa [Inv]
  | firstG u v eq => exact ⟨h,eq⟩
  | firstV u v eq => exact ⟨by rw [eq];exact h,eq⟩
  | switch u v x y eq g => exact ⟨by rw [←eq]; exact h.1,g⟩
  | finishG => exact h.1
  | finishV u v => change A (v.1-i.1); rw [←h.2]; exact h.1
  | emptyChain => exact h
  | rowExit k s a =>
    change i=k at h
    subst k
    exact ⟨s.1,s.1,a,a,rfl⟩
  | cellExit k s a | chainExit k s a => exact exitDisp _ _ _ a h

theorem arrives (i : Index G H) {x y : Node G H} {p : Route (Node G H)}
    (w : Walk (Arc A) x y p) (h : Inv A i x) : Inv A i y := by
  induction w with
  | nil => exact h
  | step e _ ih => exact ih (invariant i e h)

theorem cellDisplacement (i : Index G H) {k : G × H × H} {p : Route (Node G H)}
    (w : Walk (Arc A) (root i) (sink k) p) :
    ∃ a b, A a ∧ A b ∧ k.1 = i.1 + a + b := arrives i w rfl

theorem uniqueExit (rig : Rigid A K) (hk : 2 ≤ K)
    {i s k t : Index G H} (hs : A s.1) (ht : A t.1)
    (key : exitKey i s = exitKey k t)
    (reach : i=k ∨ A ((k+t).1 - i.1)) : i=k ∧ s=t := by
  rcases reach with rfl|h
  · exact ⟨rfl,keySameRow rig hk hs ht key⟩
  obtain ⟨f,g⟩ := Prod.mk.inj key
  have eq : ((k+t).1-i.1)+t.1 = s.1+s.1 := by
    apply add_left_cancel (a:=i.1)
    rw [←add_assoc,add_sub_cancel,←add_assoc]
    exact f.symm
  obtain ⟨_,e⟩ := pair_rigid rig hk h ht hs eq
  have st : s=t := Prod.ext e.symm (Prod.mk.inj g).2
  subst t
  exact ⟨Prod.ext (add_right_cancel (add_right_cancel f)) (Prod.mk.inj g).1,rfl⟩

theorem uniqueEntrance (rig : Rigid A K) (hk : 2 ≤ K)
    {i s k t : Index G H} (hs : A s.1) (ht : A t.1)
    (key : exitKey i s = exitKey k t)
    {p : Route (Node G H)}
    (w : Walk (Arc A) (root i) (priv k) p ∨
      Walk (Arc A) (root i) (signal (k+t)) p ∨ Walk (Arc A) (root i) (last (k+t)) p) :
    i=k ∧ i+s=k+t := by
  have reach : i=k ∨ A ((k+t).1-i.1) := by
    rcases w with w|w|w
    · exact .inl (arrives i w rfl)
    · exact .inr (arrives i w rfl)
    · exact .inr (arrives i w rfl)
  obtain ⟨a,b⟩ := uniqueExit rig hk hs ht key reach
  exact ⟨a,by rw [a,b]⟩

theorem rowSuffix (rig : Rigid A K) (hk : 2 ≤ K)
    {i u w s : G} (hs : A s) (hu : A (u-i)) (hw : A (w-u)) (endpt : w = i+s+s) :
    u = i+s := by
  have eq : u-i + (w-u) = s+s := by
    rw [add_comm (u-i),sub_add_sub_cancel,endpt,add_assoc,add_sub_cancel_left]
  exact sub_eq_iff_eq_add'.mp (pair_rigid rig hk hu hw hs eq).1

#print axioms uniqueEntrance
#print axioms cellDisplacement
#print axioms rowSuffix
end BitScale.Projected
