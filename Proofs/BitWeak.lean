import Review
import AnalysisBounds

namespace BitScale.WeakRect
open KleinSwap
variable {a b : ℕ}
abbrev R (a : ℕ) := Fin (a+1)
abbrev V (a b : ℕ) :=
  (R a × Fin 3) ⊕ ((R b × Fin 5) ⊕ ((Fin a × Fin 2) ⊕ Fin 2)) ⊕
    ((Fin 9 × Fin (a+b+1) × Fin 2) ⊕ (Fin a × Fin 6) ⊕ Fin 2)

def stage : V a b → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def G (x y : V a b) := stage y = stage x + 1
def root (i : R a) (k : Fin 3) : V a b := .inl (i,k)
def col (j : R b) (k : Fin 5) : V a b := .inr (.inl (.inl (j,k)))
def bridge (i : Fin a) (k : Fin 2) : V a b := .inr (.inl (.inr (.inl (i,k))))
def sink (i : R a) (j : R b) (k : Fin 9) : V a b :=
  .inr (.inr (.inl (k,⟨i.val+b-j.val,by omega⟩,⟨i.val%2,by omega⟩)))
def separate (i : Fin a) (k : Fin 6) : V a b := .inr (.inr (.inr (.inl (i,k))))
def initial (k : Fin 2) : V a b := .inr (.inr (.inr (.inr k)))
def initV (k : Fin 2) : V a b := .inr (.inl (.inr (.inr k)))
def cy (x y : V a b) := (x = initV 0 ∧ y = initV 1) ∨ (x = initV 1 ∧ y = initV 0)
def graph (x y : V a b) := G x y ∨ cy x y

theorem card (a b : ℕ) : Fintype.card (V a b) ≤ 29*(a+1)+23*(b+1) := by
  simp [V,R,Fintype.card_sum,Fintype.card_prod]
  omega

theorem packing {i i' : R a} {j j' : R b} {k k' : Fin 9}
    (eq : sink i j k = sink i' j' k') :
    k = k' ∧ i.val + j'.val = i'.val + j.val ∧
    ((i = i' ∧ j = j') ∨ (i.val + 2 ≤ i'.val ∧ j.val + 2 ≤ j'.val) ∨
      (i'.val + 2 ≤ i.val ∧ j'.val + 2 ≤ j.val)) := by
  simp only [sink, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq,Fin.mk.injEq] at eq
  obtain ⟨eqk,ed,ep⟩ := eq
  refine ⟨eqk,by omega,?_⟩
  by_cases h : i = i'
  · subst i'; exact .inl ⟨rfl,Fin.ext (by omega)⟩
  · right
    have neq := mt Fin.ext h
    omega

abbrev Price (a b : ℕ) := Edge (V a b) → ℤ
def pair (w : Price a b) (g h u v t : V a b) :=
  Short graph w g t (Two g v t) ∧ Short graph w h t (Two h u t) ∧
  Short graph w g t (Two g u t) ∧ Short graph w h t (Two h v t)

theorem toTest {w : Price a b} {g h u v t : V a b} (r : pair w g h u v t) :
    Tied (w (g,u)) (w (g,v)) (w (h,u)) (w (h,v)) :=
  forceTie r.1 r.2.1 r.2.2.1 r.2.2.2

def cell (w : Price a b) (i : R a) (j : R b) : Cell :=
  let e := fun k => Entry.mk (w (root i 0,col j k)) (w (root i 1,col j k)) (w (root i 2,col j k))
  ⟨e 0,e 1,e 2,e 3,e 4⟩

def withinCell (w : Price a b) (i : R a) (j : R b) :=
  pair w (root i 0) (root i 1) (col j 1) (col j 0) (sink i j 0) ∧
  pair w (root i 0) (root i 2) (col j 2) (col j 1) (sink i j 1) ∧
  pair w (root i 1) (root i 2) (col j 2) (col j 0) (sink i j 2) ∧
  pair w (root i 0) (root i 1) (col j 3) (col j 2) (sink i j 3) ∧
  pair w (root i 1) (root i 2) (col j 3) (col j 1) (sink i j 4) ∧
  pair w (root i 0) (root i 2) (col j 4) (col j 3) (sink i j 5) ∧
  pair w (root i 1) (root i 2) (col j 4) (col j 0) (sink i j 6)

def acrossColumn (w : Price a b) (i : R a) (j : Fin b) :=
  pair w (root i 0) (root i 2) (col j.succ 1) (col j.castSucc 4) (sink i j.castSucc 7) ∧
  pair w (root i 0) (root i 2) (col j.castSucc 0) (col j.succ 0) (sink i j.castSucc 8)

def acrossRow (w : Price a b) (i : Fin a) :=
  pair w (root i.castSucc 0) (root i.castSucc 2) (bridge i 1) (col (Fin.last b) 4) (separate i 0) ∧
  pair w (root i.castSucc 0) (root i.castSucc 2) (col (Fin.last b) 0) (bridge i 0) (separate i 1) ∧
  pair w (root i.succ 0) (root i.succ 2) (col 0 1) (bridge i 1) (separate i 2) ∧
  pair w (root i.succ 0) (root i.succ 2) (bridge i 0) (col 0 0) (separate i 3) ∧
  pair w (root i.succ 0) (root i.castSucc 0) (bridge i 1) (bridge i 0) (separate i 4) ∧
  pair w (root i.succ 2) (root i.castSucc 2) (bridge i 0) (bridge i 1) (separate i 5)

structure Requests (w : Price a b) : Prop where
  start₀ : pair w (root 0 0) (root 0 2) (initV 0) (col 0 0) (initial 0)
  start₁ : pair w (root 0 0) (root 0 2) (initV 1) (col 0 1) (initial 1)
  cw : Short graph w (root 0 0) (initV 1) (Two (root 0 0) (initV 0) (initV 1))
  ccw : Short graph w (root 0 2) (initV 0) (Two (root 0 2) (initV 1) (initV 0))
  cells : ∀ i j, withinCell w i j
  columns : ∀ i j, acrossColumn w i j
  rows : ∀ i, acrossRow w i

theorem valid {w : Price a b} (h : Requests w) (i : R a) (j : R b) :
    Weak (cell w i j) := by
  obtain ⟨p,q,r,s,t,u,v⟩ := h.cells i j
  exact ⟨toTest p,toTest q,toTest r,toTest s,toTest t,toTest u,toTest v⟩

theorem columnLink {w : Price a b} (h : Requests w) (i : R a) (j : Fin b) :
    WeakTransfer (cell w i j.castSucc) (cell w i j.succ) := by
  obtain ⟨p,q⟩ := h.columns i j
  left
  exact ⟨toTest p, toTest q⟩

theorem rowLink {w : Price a b} (h : Requests w) (i : Fin a) :
    WeakTransfer (cell w i.castSucc (Fin.last b)) (cell w i.succ 0) := by
  obtain ⟨p,q,r,s,t,u⟩ := h.rows i
  right
  exact ⟨w (root i.castSucc 0,bridge i 0),w (root i.castSucc 0,bridge i 1),
    w (root i.castSucc 2,bridge i 0),w (root i.castSucc 2,bridge i 1),
    w (root i.succ 0,bridge i 0),w (root i.succ 0,bridge i 1),
    w (root i.succ 2,bridge i 0),w (root i.succ 2,bridge i 1),
    toTest p,toTest q,
    toTest r,toTest s,
    toTest t,toTest u⟩
end BitScale.WeakRect


namespace BitScale.WeakRect
open KleinSwap
variable {a b : ℕ}

theorem start {w : Price a b} (h : Requests w)
    (pos : ∀ x y, graph x y → 1 ≤ w (x,y)) : 2 ≤ input (cell w 0 0) := by
  have pre := shortPrefix h.start₁.2.2.1
  have post := shortPrefix h.start₀.2.1
  have e := cycle h.cw h.ccw pre post
  have r := tie (toTest h.start₀)
  have s := tie (toTest h.start₁)
  have u := pos (initV 0) (initV 1) (.inr (.inl ⟨rfl,rfl⟩))
  have v := pos (initV 1) (initV 0) (.inr (.inr ⟨rfl,rfl⟩))
  simp only [input,cell,Y]
  linarith

theorem growth {w : Price a b} (h : Requests w) (pos : ∀ x y, graph x y → 1 ≤ w (x,y)) (i : R a) (j : R b) :
    input (cell w i j) ≥ 2 * 2^(i.val*(b+1) + j.val) := by
  have inRow (r : R a) (start : input (cell w r 0) ≥ 2*2^(r.val*(b+1)))
      (c : R b) : input (cell w r c) ≥ 2*2^(r.val*(b+1) + c.val) := by
    induction c using Fin.induction with
    | zero => simpa using start
    | succ c ih =>
      have d := (weakDouble (valid h r c.castSucc)).1
      have tr := weakPass (columnLink h r c)
      simp only [Fin.val_castSucc,Fin.val_succ,←Nat.add_assoc,pow_succ] at ih ⊢
      linarith
  apply inRow
  induction i using Fin.induction with
  | zero =>
    simpa using start h pos
  | succ r ih =>
    have bound := inRow r.castSucc ih (Fin.last b)
    have d := (weakDouble (valid h r.castSucc (Fin.last b))).1
    have tr := weakPass (rowLink h r)
    simp only [Fin.val_castSucc,Fin.val_last,Fin.val_succ] at bound ⊢
    rw [show (r.val + 1)*(b+1) = r.val*(b+1) + b + 1 by ring,pow_succ]
    linarith

theorem weakPeak {w : Price a b} (h : Requests w) (peak : ℤ)
    (bounds : ∀ x y, graph x y → 1 ≤ w (x,y) ∧ w (x,y) ≤ peak) :
    2^((a+1)*(b+1)) + 1 ≤ peak := by
  have lower := growth h (fun x y e => (bounds x y e).1) (Fin.last a) (Fin.last b)
  have d := (weakDouble (valid h (Fin.last a) (Fin.last b))).1
  have upper : output (cell w (Fin.last a) (Fin.last b)) ≤ 2*(peak-1) := by
    have e (k : Fin 3) (t : Fin 5) := bounds (root (Fin.last a) k) (col (Fin.last b) t) (.inl rfl)
    unfold output Y cell
    simp only
    linarith only [e 0 4,e 2 4,e 0 0,e 2 0]
  simp only [Fin.val_last] at lower
  rw [show (a+1)*(b+1) = a*(b+1) + b + 1 by ring,pow_succ]
  linarith

theorem weakBits {w : Price a b} (h : Requests w) {bits : ℕ} (fit : Fits graph w bits) :
    (a+1)*(b+1) ≤ bits := by
  have u := weakPeak h (2^bits-1) (fun x y e => ⟨(fit x y e).1,by have := (fit x y e).2; omega⟩)
  by_contra! bad
  have p : (2:ℤ)^(bits+1) ≤ 2^((a+1)*(b+1)) := pow_le_pow_right₀ (by decide) bad
  rw [pow_succ] at p
  have q : (1:ℤ) ≤ 2^bits := one_le_pow₀ (by decide)
  linarith

theorem weakFamily (n p : ℕ) (hn : 256 ≤ n) (hp : 3 ≤ p) (hpn : p ≤ n) :
    ∃ a b, Fintype.card (V a b) ≤ n ∧ 3*(a+1) ≤ p ∧
      ∀ w : Price a b, Requests w → ∀ bits, Fits graph w bits → p*n ≤ 65536*bits := by
  obtain ⟨a,b,ha,hb,hp',size,prod⟩ := sizeChoice n p hn hp hpn
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      refine ⟨a,b,by have := card a b; omega,hp',fun w h bits fit => ?_⟩
      exact prod.trans (Nat.mul_le_mul_left _ (weakBits h fit))
#print axioms packing
#print axioms weakPeak
#print axioms weakFamily
end BitScale.WeakRect

namespace BitScale.WeakRect
open KleinSwap
variable {a b : ℕ}

theorem uniformBound {α : Type} [Fintype α] (f : α → ℤ) :
    ∃ B : ℤ, 1 ≤ B ∧ ∀ x, |f x| ≤ B := by
  classical
  let s := insert (1:ℤ) (Finset.univ.image fun x => |f x|)
  have e : s.Nonempty := ⟨1,by simp [s]⟩
  exact ⟨s.max' e,Finset.le_max' s 1 (by simp [s]),
    fun x => Finset.le_max' s _ (by simp [s])⟩


theorem levels {x y : V a b} (e : graph x y) :
    (stage y = stage x + 1) ∨ (stage x = 1 ∧ stage y = 1) := by
  rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl e
  · exact .inr ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem shortCost (w : Price a b) (g t : V a b) (rg : stage g = 0)
    (c : ℤ) (ending : stage t = 1 ∨ stage t = 2)
    (cs : ∀ x y, cy x y → w (g,y) ≤ w (g,x) + w (x,y))
    (one : stage t = 1 → c ≤ w (g,t))
    (two : stage t = 2 → ∀ x, stage x = 1 → c ≤ w (g,x)+w (x,t)) :
    ∀ p, Walk graph g t p → c ≤ cost w p := by
  have bound (z : V a b) : stage z ≤ 2 := by
    rcases z with z|z|z <;> simp [stage]
  have aux {u v : V a b} {q : Route (V a b)} (r : Walk graph u v q) :
      v = t → stage u = 1 → c ≤ w (g,u) + cost w q := by
    induction r with
    | nil =>
      intro eq h
      subst t
      simpa [cost] using one h
    | @step u y v p e tail ih =>
      intro eq h
      have add : cost w ((u,y)::p) = w (u,y) + cost w p := by simp [cost]
      rw [add]
      rcases e with h'|h'
      · unfold G at h'
        cases tail with
        | nil =>
          subst t
          simpa [cost] using two (by omega) u h
        | @step _ z _ _ e' _ =>
          have := levels e'
          have := bound z
          omega
      · have m : stage y = 1 := by rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
        linarith [cs u y h',ih eq m]
  intro p h
  cases h with
  | nil => omega
  | @step x y z l e tail =>
    have m := levels e
    have h := aux tail rfl (by omega)
    simpa [cost] using h

structure Job (a b : ℕ) where
  g : V a b
  h : V a b
  u : V a b
  v : V a b
  t : V a b
  target : ℤ

def Job.inside (j : Job a b) (x : V a b) := x = j.u ∨ x = j.v

structure Good (d : Price a b) (j : Job a b) : Prop where
  rootG : stage j.g = 0
  rootH : stage j.h = 0
  midU : stage j.u = 1
  midV : stage j.v = 1
  endT : stage j.t = 2
  distinct : j.u ≠ j.v
  gap : d (j.g,j.u) - d (j.h,j.u) = d (j.g,j.v) - d (j.h,j.v)

def payment (d : Price a b) (j : Job a b) (x : V a b) : ℤ := by
  classical
  exact j.target - d (j.g,x)

def Separation (d : Price a b) (j k : Job a b) :=
  ∀ x, k.inside x → ¬j.inside x ∧
    j.target < d (j.g,x) + payment d k x ∧
    d (j.h,j.u) + payment d j j.u < d (j.h,x) + payment d k x

theorem realize {J : Job a b → Prop} (d : Price a b)
    (good : ∀ j, J j → Good d j)
    (incl : ∀ g, stage g = 0 → ∀ x y, cy x y → d (g,y) ≤ d (g,x) + 1)
    (firstA : d (root 0 0,initV 1) = d (root 0 0,initV 0) + 1)
    (firstC : d (root 0 2,initV 0) = d (root 0 2,initV 1) + 1)
    (separateJobs : ∀ j k, J j → J k → j.t = k.t → j ≠ k → Separation d j k) :
    ∃ w : Price a b, (∀ x y, graph x y → 1 ≤ w (x,y)) ∧
      Short graph w (root 0 0) (initV 1) (Two (root 0 0) (initV 0) (initV 1)) ∧
      Short graph w (root 0 2) (initV 0) (Two (root 0 2) (initV 1) (initV 0)) ∧
      ∀ j, J j → pair w j.g j.h j.u j.v j.t := by
  classical

  let bonus (x t : V a b) := fun j : Job a b => J j ∧ j.t = t ∧ j.inside x
  let pay := fun x t => if h : ∃ j, bonus x t j then payment d h.choose x else 0
  have same (j : Job a b) (hj : J j) (x : V a b) (hx : j.inside x) :
      pay x j.t = payment d j x := by
    have e : ∃ k, bonus x j.t k := ⟨j,hj,rfl,hx⟩
    unfold pay
    rw [dite_eq_left e]
    have eq : e.choose = j := by
      by_contra ne
      exact (separateJobs _ _ e.choose_spec.1 hj e.choose_spec.2.1 ne x hx).1 e.choose_spec.2.2
    rw [eq]
  let raw := fun e : Edge (V a b) => if stage e.1 = 0 then d e else
    if ∃ j, bonus e.1 e.2 j then pay e.1 e.2 else 0
  obtain ⟨C,hC,bc⟩ := uniformBound raw
  let w := fun e : Edge (V a b) =>
    if stage e.1 = 1 ∧ stage e.2 = 1 then (1:ℤ) else raw e + C + 1 + if stage e.1 = 1 ∧ ¬ ∃ j, bonus e.1 e.2 j then 5*C else 0
  have pw (e : Edge (V a b)) : 1 ≤ w e := by
    have h := abs_le.mp (bc e)
    unfold w; split; · omega
    split <;> omega
  have first (r x : V a b) (hr : stage r = 0) : w (r,x) = d (r,x) + C + 1 := by
    simp [w,raw,hr]
  have last (j : Job a b) (hj : J j) (x : V a b) (hx : j.inside x) :
      w (x,j.t) = payment d j x + C + 1 := by
    have h := good _ hj
    have m : stage x = 1 := by rcases hx with rfl|rfl; exact h.midU; exact h.midV
    have e : ∃ k, bonus x j.t k := ⟨j,hj,rfl,hx⟩
    simp [w,raw,m,e,same j hj x hx,h.endT]
  have other (j : Job a b) (hj : J j) (x : V a b) (mx : stage x = 1) (out : ¬j.inside x) :
      w (j.g,j.v) + w (j.v,j.t) < w (j.g,x) + w (x,j.t) ∧
      w (j.h,j.u) + w (j.u,j.t) < w (j.h,x) + w (x,j.t) := by
    have h := good _ hj
    by_cases ex : ∃ k, bonus x j.t k
    · obtain ⟨k,hk,eq,hx⟩ := ex
      have ne : j ≠ k := fun e => out (e.symm ▸ hx)
      obtain ⟨_,s,g⟩ := separateJobs j k hj hk eq.symm ne x hx
      have px := last k hk x hx
      rw [eq] at px
      rw [px, first _ _ h.rootG, first _ _ h.rootG, first _ _ h.rootH, first _ _ h.rootH,
        last j hj _ (.inr rfl),last j hj _ (.inl rfl)]
      have pp : payment d j j.v = j.target - d (j.g,j.v) := by simp [payment]
      omega
    · have missing : w (x,j.t) = 0 + C + 1 + 5*C := by simp [w,raw,mx,ex,h.endT]
      have small (r z : V a b) (hr : stage r = 0) (mz : stage z = 1) (hz : j.inside z) :
          w (r,z) + w (z,j.t) < w (r,x) + w (x,j.t) := by
        have e : ∃ k, bonus z j.t k := ⟨j,hj,rfl,hz⟩
        have h₁ := (abs_le.mp (bc (r,z))).2
        have h₂ := (abs_le.mp (bc (z,j.t))).2
        have h₃ := pw (r,x)
        rw [missing]
        have t₁ : w (r,z) = raw (r,z) + C + 1 := by simp [w,hr]
        have t₂ : w (z,j.t) = raw (z,j.t) + C + 1 := by simp [w,e,h.endT]
        omega
      exact ⟨small _ _ h.rootG h.midV (.inr rfl),small _ _ h.rootH h.midU (.inl rfl)⟩

  have cyc (x y : V a b) (h : cy x y) : w (x,y) = 1 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [w,initV,stage]
  have cs (g : V a b) (hg : stage g = 0) (x y : V a b) (h : cy x y) :
      w (g,y) ≤ w (g,x) + w (x,y) := by
    rw [first _ _ hg,first _ _ hg,cyc _ _ h]
    linarith [incl g hg x y h]
  have prefixPath (g x y : V a b) (hg : stage g = 0) (mx : stage x = 1)
      (my : stage y = 1) (e : cy x y) (h : d (g,y) = d (g,x)+1) :
      Short graph w g y (Two g x y) := by
    refine ⟨.step (.inl (by unfold G; omega)) (.step (.inr e) (.nil _)),?_⟩
    apply shortCost w g y hg _ (.inl my) (cs g hg)
    · intro _
      simp only [cost,Two,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      rw [first _ _ hg,first _ _ hg,cyc _ _ e]; omega
    · intro z; omega
  refine ⟨w,fun x y _ => pw _,prefixPath _ _ _ rfl rfl rfl (.inl ⟨rfl,rfl⟩) firstA,
    prefixPath _ _ _ rfl rfl rfl (.inr ⟨rfl,rfl⟩) firstC,?_⟩
  intro j hj
  have h := good j hj
  have pp : payment d j j.v = j.target - d (j.g,j.v) := rfl
  have qq : payment d j j.u = j.target - d (j.g,j.u) := rfl
  have equalG : w (j.g,j.u) + w (j.u,j.t) = w (j.g,j.v) + w (j.v,j.t) := by
    rw [first _ _ h.rootG,first _ _ h.rootG,last j hj _ (.inl rfl),last j hj _ (.inr rfl)]
    omega
  have equalH : w (j.h,j.u) + w (j.u,j.t) = w (j.h,j.v) + w (j.v,j.t) := by
    rw [first _ _ h.rootH,first _ _ h.rootH,last j hj _ (.inl rfl),last j hj _ (.inr rfl)]
    have g := h.gap
    omega
  have weak (r z : V a b) (hr : stage r = 0) (mz : stage z = 1)
      (best : ∀ x, stage x = 1 → w (r,z)+w (z,j.t) ≤ w (r,x)+w (x,j.t)) :
      Short graph w r j.t (Two r z j.t) := by
    refine ⟨.step (.inl (by simp [G,hr,mz])) (.step (.inl (by simp [G,mz,h.endT])) (.nil _)),?_⟩
    apply shortCost w r j.t hr _ (.inr h.endT) (cs r hr)
    · intro e; have := h.endT; omega
    · intro _ x hx; simpa [cost,Two] using best x hx
  refine ⟨weak _ _ h.rootG h.midV ?_,weak _ _ h.rootH h.midU ?_,
    weak _ _ h.rootG h.midU ?_,weak _ _ h.rootH h.midV ?_⟩
  all_goals
    intro x mx
    by_cases e : j.inside x
    · rcases e with rfl|rfl <;> omega
    · have u := other j hj x mx e
      omega
end BitScale.WeakRect



namespace BitScale.WeakRect
open KleinSwap
variable {a b : ℕ}

def later (j : R b) : R b := ⟨min (j.val+1) b,by omega⟩
theorem laterSucc (j : Fin b) : later j.castSucc = j.succ := by
  apply Fin.ext
  exact min_eq_left (by simp)

def signal (i : R a) (j : R b) : ℤ := 2 * 2^(i.val*(b+1)+j.val)
def bias (_j : R b) : ℤ := 0
theorem colStep (i : R a) (j : R b) (hj : j.val < b) :
    signal i (later j) = 2*signal i j ∧ bias (later j) = bias j := by
  have hz : (later j).val = j.val+1 := min_eq_left (by omega)
  unfold signal bias
  rw [hz,←Nat.add_assoc,pow_succ]
  constructor <;> push_cast; linarith
theorem rowStep (i : Fin a) (b : ℕ) :
    signal i.succ (0:R b) = 2*signal i.castSucc (Fin.last b) := by
  simp only [signal, Fin.val_zero,Fin.val_succ,Fin.val_last,Fin.val_castSucc,Nat.add_zero]
  rw [show (i.val+1)*(b+1) = i.val*(b+1) + b + 1 by ring,pow_succ]
  linarith

def offset (z _h : ℤ) (s : Fin 3) (x : Fin 5) : ℤ :=
  match s.val,x.val with
  | 0,_ => 0
  | 1,2 => -z
  | 1,3 => -z
  | 1,4 => -(2*z)
  | 1,_ => 0
  | _,0 => 0
  | _,1 => -z
  | _,2 => -z
  | _,_ => -(2*z)

def offsetTable (p : (R a × Fin 3) × (R b × Fin 5)) :=
  offset (signal p.1.1 p.2.1) (bias p.2.1) p.1.2 p.2.2

def linkCost (_i : R a) (s : Fin 3) (r : Fin a) (x : Fin 2) (b : ℕ) : ℤ :=
  if s = 0 then 0 else if x = 0 then 0 else -(2*signal r.castSucc (Fin.last b))

def initCost (s : Fin 3) (x : Fin 2) : ℤ :=
  if x = 0 then 0 else if s = 0 then 1 else -1

def d (K : ℤ) : Price a b
  | (.inl (i,s),.inr (.inl (.inl (j,x)))) =>
    K*((i.val:ℤ)-j.val)^2 + offset (signal i j) (bias j) s x
  | (.inl (i,s),.inr (.inl (.inr (.inl (r,x))))) => linkCost i s r x b
  | (.inl (_,s),.inr (.inl (.inr (.inr x)))) => initCost s x
  | _ => 0

def target (K : ℤ) (i : R a) (j : R b) := (2*((i.val:ℤ)-j.val)-1)*K*i.val

def shared (K : ℤ) (i : R a) (j : R b) (k : Fin 9) : Job a b :=
  let build := fun s r u v => Job.mk (root i s) (root i r) u v (sink i j k) (target K i j)
  match k.val with
  | 0 => build 0 1 (col j 1) (col j 0)
  | 1 => build 0 2 (col j 2) (col j 1)
  | 2 => build 1 2 (col j 2) (col j 0)
  | 3 => build 0 1 (col j 3) (col j 2)
  | 4 => build 1 2 (col j 3) (col j 1)
  | 5 => build 0 2 (col j 4) (col j 3)
  | 6 => build 1 2 (col j 4) (col j 0)
  | 7 => build 0 2 (col (later j) 1) (col j 4)
  | _ => build 0 2 (col j 0) (col (later j) 0)

def rowJob (i : Fin a) (k : Fin 6) : Job a b :=
  let build := fun g h u v => Job.mk g h u v (separate i k) 0
  let l := i.castSucc
  let r := i.succ
  match k.val with
  | 0 => build (root l 0) (root l 2) (bridge i 1) (col (Fin.last b) 4)
  | 1 => build (root l 0) (root l 2) (col (Fin.last b) 0) (bridge i 0)
  | 2 => build (root r 0) (root r 2) (col 0 1) (bridge i 1)
  | 3 => build (root r 0) (root r 2) (bridge i 0) (col 0 0)
  | 4 => build (root r 0) (root l 0) (bridge i 1) (bridge i 0)
  | _ => build (root r 2) (root l 2) (bridge i 0) (bridge i 1)

def startJob (k : Fin 2) : Job a b :=
  ⟨root 0 0,root 0 2,initV k,col 0 ⟨k.val,by omega⟩,initial k,0⟩
def bundle (K : ℤ) (j : Job a b) :=
  (∃ x, j = startJob x) ∨ (∃ i k, j = rowJob i k) ∨
  ∃ i l k, j = shared K i l k ∧ (k.val < 7 ∨ l.val < b)

theorem startGood (K : ℤ) (x : Fin 2) : Good (d K) (startJob x : Job a b) := by
  have h : x = 0 ∨ x = 1 := by omega
  rcases h with rfl|rfl <;> constructor <;> first | rfl | norm_num [startJob,d,root,col,initV,initCost,offset,signal,bias]

theorem rowGood (K : ℤ) (i : Fin a) (k : Fin 6) : Good (d K) (rowJob i k : Job a b) := by
  have step := rowStep i b
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases casesK with rfl|rfl|rfl|rfl|rfl|rfl <;>
    constructor <;> first | rfl | (simp [rowJob,col,bridge,root,d,offset,linkCost,step])
end BitScale.WeakRect


namespace BitScale.WeakRect
variable {a b : ℕ}

theorem sharedGood (K : ℤ) (i : R a) (j : R b) (k : Fin 9)
    (h : k.val < 7 ∨ j.val < b) : Good (d K) (shared K i j k) := by
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases casesK with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    try
      have lt : j.val < b := by omega
      obtain ⟨hs,hb⟩ := colStep i j lt
      have ne : j ≠ later j := by
        intro e
        have w := congrArg Fin.val e
        simp [later] at w
        omega
  all_goals
    constructor <;> first | rfl | (simp [shared,col,root,d,offset])
  all_goals omega

theorem bundleGood (K : ℤ) (j : Job a b) (h : bundle K j) : Good (d K) j := by
  rcases h with ⟨x,rfl⟩|⟨i,k,rfl⟩|⟨i,l,k,rfl,g⟩
  · exact startGood _ _
  · exact rowGood _ _ _
  · exact sharedGood _ _ _ _ g

theorem sharedSink (K : ℤ) (i : R a) (j : R b) (k : Fin 9) :
    (shared K i j k).t = sink i j k ∧ (shared K i j k).target = target K i j := by
  unfold shared
  dsimp only
  split <;> exact ⟨rfl,rfl⟩

theorem rowSink (i : Fin a) (k : Fin 6) :
    (rowJob i k : Job a b).t = separate i k := by
  unfold rowJob
  dsimp only
  split <;> rfl

theorem sharedRoots (K : ℤ) (i : R a) (j : R b) (k : Fin 9) :
    ∃ s t, (shared K i j k).g = root i s ∧ (shared K i j k).h = root i t := by
  unfold shared
  dsimp only
  split <;> exact ⟨_,_,rfl,rfl⟩

theorem sharedMid (K : ℤ) (i : R a) (j : R b) (k : Fin 9)
    (x : V a b) (h : (shared K i j k).inside x) :
    ∃ c s, x = col c s ∧ (c.val = j.val ∨ c.val = j.val + 1) := by
  have bound : (later j).val = j.val ∨ (later j).val = j.val+1 := by unfold later; simp; omega
  unfold shared at h
  dsimp only at h
  split at h <;> rcases h with rfl|rfl <;>
    first | exact ⟨j,_,rfl,.inl rfl⟩ | exact ⟨later j,_,rfl,bound⟩
end BitScale.WeakRect




namespace BitScale.WeakRect
variable {a b : ℕ}
theorem expensive (K : ℤ) (hk : 0 ≤ K) (i r : R a) (j l c : R b)
    (diag : i.val+l.val=r.val+j.val)
    (dist : i.val + 2 ≤ r.val ∨ r.val + 2 ≤ i.val)
    (near : c.val = l.val ∨ c.val = l.val + 1) :
    target K i j + 2*K ≤
      K*((i.val:ℤ)-c.val)^2 + (target K r l - K*((r.val:ℤ)-c.val)^2) := by
  let e : ℤ := (i.val:ℤ)-r.val
  let q : ℤ := (c.val:ℤ)-l.val
  have de : e ≤ -2 ∨ 2 ≤ e := by unfold e; omega
  have dq : q = 0 ∨ q = 1 := by unfold q; omega
  have g : 2 ≤ e^2+(1-2*q)*e := by
    rcases de with de|de <;> rcases dq with dq|dq <;> rw [dq] <;> nlinarith
  have jv : (j.val:ℤ) = (i.val:ℤ) + l.val - r.val := by omega
  unfold target
  rw [jv]
  have h := mul_le_mul_of_nonneg_left g hk
  unfold e q at h
  linarith only [h]

theorem crossShared (K B : ℤ) (hB : 1 ≤ B) (hk : K = 8*B)
    (low : ∀ p : (R a × Fin 3) × (R b × Fin 5), |offsetTable p| ≤ B)
    (i r : R a) (j l : R b) (k k' : Fin 9)
    (eq : (shared K i j k).t = (shared K r l k').t)
    (ne : shared K i j k ≠ shared K r l k') :
    Separation (d K) (shared K i j k) (shared K r l k') := by
  rw [(sharedSink ..).1,(sharedSink ..).1] at eq
  obtain ⟨rfl,diag,dist⟩ := packing eq
  rcases dist with ⟨rfl,rfl⟩|dist
  · contradiction
  intro x hx
  obtain ⟨c,s,rfl,near⟩ := sharedMid _ _ _ _ _ hx
  have apart : ¬(shared K i j k).inside (col c s) := by
    intro h
    obtain ⟨c',s',e,g⟩ := sharedMid _ _ _ _ _ h
    have ec : c = c' := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj e)))).1
    subst c'
    omega
  have far := expensive K (by omega) i r j l c diag (by omega) near
  obtain ⟨f,g,ef,eg⟩ := sharedRoots K i j k
  obtain ⟨p,q,ep,_⟩ := sharedRoots K r l k
  obtain ⟨m,n,eu,_⟩ := sharedMid K i j k _ (.inl rfl)
  refine ⟨apart,?_⟩
  have small (z : R a) (y : R b) (w : Fin 3) (t : Fin 5) :
      -B ≤ offset (signal z y) (bias y) w t ∧ offset (signal z y) (bias y) w t ≤ B :=
    abs_le.mp (low ((z,w),(y,t)))
  have v1 := small i c f s
  have v2 := small i c g s
  have v3 := small r c p s
  have v4 := small i m f n
  have v5 := small i m g n
  have pay : (shared K r l k).target - d K ((shared K r l k).g,col c s) ≤ payment (d K) (shared K r l k) (col c s) := le_rfl
  rw [ep,(sharedSink K r l k).2] at pay
  simp only [d,root,col] at pay
  have own : payment (d K) (shared K i j k) (shared K i j k).u =
      (shared K i j k).target - d K ((shared K i j k).g,(shared K i j k).u) := by simp [payment]
  rw [own,ef,eg,(sharedSink K i j k).2,eu]
  simp only [d,root,col]
  constructor <;> linarith only [hB,hk,far,v1,v2,v3,v4,v5,pay]

theorem disjoint (K B : ℤ) (hB : 1 ≤ B) (hk : K = 8*B)
    (low : ∀ p : (R a × Fin 3) × (R b × Fin 5), |offsetTable p| ≤ B)
    (j k : Job a b) (hj : bundle K j) (hk' : bundle K k)
    (eq : j.t = k.t) (ne : j ≠ k) : Separation (d K) j k := by
  rcases hj with ⟨x,rfl⟩|⟨i,s,rfl⟩|⟨i,l,s,rfl,_⟩ <;>
    rcases hk' with ⟨y,rfl⟩|⟨r,t,rfl⟩|⟨r,m,t,rfl,_⟩
  · simp [initial,startJob] at eq; subst y; contradiction
  · rw [rowSink] at eq; simp [initial,startJob,separate] at eq
  · rw [(sharedSink ..).1] at eq; simp [sink,initial,startJob] at eq
  · rw [rowSink] at eq; simp [initial,startJob,separate] at eq
  · rw [rowSink,rowSink] at eq
    simp [separate] at eq
    obtain ⟨rfl,rfl⟩ := eq
    contradiction
  · rw [rowSink,(sharedSink ..).1] at eq; simp [sink,separate] at eq
  · rw [(sharedSink ..).1] at eq; simp [sink,initial,startJob] at eq
  · rw [(sharedSink ..).1,rowSink] at eq; simp [sink,separate] at eq
  · exact crossShared K B hB hk low i r l m s t eq ne
end BitScale.WeakRect



namespace BitScale.WeakRect
variable {a b : ℕ}

theorem feasible (a b : ℕ) :
    ∃ w : Price a b, (∀ x y, graph x y → 1 ≤ w (x,y)) ∧ Requests w := by
  obtain ⟨B,hB,low⟩ := uniformBound (offsetTable (a:=a) (b:=b))
  let K := 8*B
  have inc (g : V a b) (hg : stage g = 0) (x y : V a b) (h : cy x y) :
      d K (g,y) ≤ d K (g,x)+1 := by
    rcases g with ⟨i,s⟩|g|g
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [d,initV,initCost] <;> split <;> omega
    · simp [stage] at hg
    · simp [stage] at hg
  obtain ⟨w,p,cw,ccw,win⟩ := realize (d K) (bundleGood K) inc (by rfl) (by rfl)
    (disjoint K B hB rfl low)
  have cellWin (i : R a) (j : R b) (k : Fin 9) (h : k.val < 7 ∨ j.val < b) :=
    win (shared K i j k) (.inr (.inr ⟨i,j,k,rfl,h⟩))
  have rowWin (i : Fin a) (k : Fin 6) :=
    win (rowJob i k) (.inr (.inl ⟨i,k,rfl⟩))
  refine ⟨w,p,win (startJob 0) (.inl ⟨0,rfl⟩),win (startJob 1) (.inl ⟨1,rfl⟩),cw,ccw,?_,?_,?_⟩
  · intro i j
    exact ⟨cellWin i j 0 (.inl (by decide)),cellWin i j 1 (.inl (by decide)),
      cellWin i j 2 (.inl (by decide)),cellWin i j 3 (.inl (by decide)),
      cellWin i j 4 (.inl (by decide)),cellWin i j 5 (.inl (by decide)),cellWin i j 6 (.inl (by decide))⟩
  · intro i j
    have x := cellWin i j.castSucc 7 (.inr j.isLt)
    have y := cellWin i j.castSucc 8 (.inr j.isLt)
    constructor
    · rw [←laterSucc j]; exact x
    · rw [←laterSucc j]; exact y
  · intro i
    exact ⟨rowWin i 0,rowWin i 1,rowWin i 2,rowWin i 3,rowWin i 4,rowWin i 5⟩

theorem weakLower (n p : ℕ) (hn : 256 ≤ n) (hp : 3 ≤ p) (hpn : p ≤ n) :
    ∃ a b, Fintype.card (V a b) ≤ n ∧ 3*(a+1) ≤ p ∧
      (∃ w : Price a b, (∀ x y, graph x y → 1 ≤ w (x,y)) ∧ Requests w) ∧
      ∀ w : Price a b, Requests w → ∀ bits, Fits graph w bits → p*n ≤ 65536*bits := by
  obtain ⟨a,b,size,roots,lower⟩ := weakFamily n p hn hp hpn
  exact ⟨a,b,size,roots,feasible a b,lower⟩
#print axioms weakLower
end BitScale.WeakRect




namespace BitScale.WeakRect
open KleinSwap
variable {a b : ℕ}

theorem castOptimal (w : Price a b) {x y : V a b} {p : Route (V a b)}
    (h : Optimal graph w x y p) : Optimal graph (fun e => (w e:ℝ)) x y p := by
  have eq (l : Route (V a b)) : cost (fun e => (w e:ℝ)) l = ((cost w l : ℤ):ℝ) := by
    induction l with
    | nil => simp [cost]
    | cons q l ih => simp [cost] at ih ⊢; exact ih
  refine ⟨h.1,fun q walk => ?_⟩
  rw [eq,eq]
  exact_mod_cast h.2 q walk

theorem preserve {w z : Price a b} (h : Requests w)
    (keep : ∀ (i : R a) (k : Fin 3) v t,
      Optimal graph w (root i k) t (Two (root i k) v t) →
      Optimal graph z (root i k) t (Two (root i k) v t)) : Requests z := by
  have f {i j : R a} {x y : Fin 3} {u v t : V a b}
      (r : pair w (root i x) (root j y) u v t) :
      pair z (root i x) (root j y) u v t :=
    ⟨keep _ _ _ _ r.1,keep _ _ _ _ r.2.1,keep _ _ _ _ r.2.2.1,keep _ _ _ _ r.2.2.2⟩
  refine ⟨f h.start₀,f h.start₁,keep 0 0 _ _ h.cw,keep 0 2 _ _ h.ccw,?_,?_,?_⟩
  · intro i j
    obtain ⟨r,s,t,u,v,x,y⟩ := h.cells i j
    exact ⟨f r,f s,f t,f u,f v,f x,f y⟩
  · intro i j
    exact ⟨f (h.columns i j).1,f (h.columns i j).2⟩
  · intro i
    obtain ⟨r,s,t,u,v,x⟩ := h.rows i
    exact ⟨f r,f s,f t,f u,f v,f x⟩

/-- A weak two-edge request family H, indexed by roots, middle vertices
and endpoints. There is one directed two-cycle on the middle layer. -/
theorem weakRequestLower (n p : ℕ) (hn : 256 ≤ n) (hp : 3 ≤ p) (hpn : p ≤ n) :
    ∃ a b, Fintype.card (V a b) ≤ n ∧ Fintype.card (R a × Fin 3) ≤ p ∧
    ∃ H : R a × Fin 3 → V a b → V a b → Prop,
      (∃ w : Edge (V a b) → ℝ, (∀ x y, graph x y → 0 < w (x,y)) ∧
        ∀ i v t, H i v t → Optimal graph w (root i.1 i.2) t (Two (root i.1 i.2) v t)) ∧
      ∀ (z : Price a b) bits, Fits graph z bits →
        (∀ i v t, H i v t → Optimal graph z (root i.1 i.2) t (Two (root i.1 i.2) v t)) →
        p*n ≤ 65536*bits := by
  obtain ⟨a,b,sz,rt,⟨w,pos,ok⟩,lb⟩ := weakLower n p hn hp hpn
  let H := fun i : R a × Fin 3 => fun v t =>
    Optimal graph w (root i.1 i.2) t (Two (root i.1 i.2) v t)
  refine ⟨a,b,sz,?_,H,⟨fun e => (w e:ℝ),?_,fun i v t h => castOptimal w h⟩,?_⟩
  · simpa [R,Fintype.card_prod,mul_comm] using rt
  · intro x y e
    change 0 < (w (x,y):ℝ)
    exact_mod_cast (show 0 < w (x,y) by have := pos x y e; omega)
  · intro z bits fit win
    exact lb z (preserve ok (fun i k v t => win (i,k) v t)) bits fit

#print axioms weakRequestLower
end BitScale.WeakRect
