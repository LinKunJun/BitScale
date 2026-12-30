import Strip
import MinorStrip
namespace BitScale.Strip
open KleinSwap Finset Minor
variable {q : ℕ}

abbrev Vertex (q : ℕ) := Fin (2*q+3) × Fin (2*q)
def raw (a : Vertex q) : V := (a.1.val,a.2.val)
def toRaw (e : Edge (Vertex q)) : Edge V := (raw e.1,raw e.2)
def graph (q : ℕ) (a b : Vertex q) := G q (raw a) (raw b)
def weight (π : Equiv.Perm (Fin q)) (e : Edge (Vertex q)) := price π (toRaw e)

theorem vertexCount (q : ℕ) : Fintype.card (Vertex q) = 4*q*(q+1)+2*q := by
  simp only [Vertex,Fintype.card_prod,Fintype.card_fin]
  ring

theorem topo {x y : Vertex q} (edge : graph q x y) : x.1.val < y.1.val :=
  levels _ _ edge

def back (hq : 0 < q) (x : V) : Vertex q :=
  (⟨min x.1 (2*q+2),by omega⟩,⟨min x.2 (2*q-1),by omega⟩)
def backEdge (hq : 0 < q) (e : Edge V) : Edge (Vertex q) := (back hq e.1,back hq e.2)

theorem leftInv (hq : 0 < q) (i : Vertex q) : back hq (raw i) = i := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [back,raw] <;> omega
theorem rightInv (hq : 0 < q) (x : V) (a : x.1 ≤ 2*q+2) (b : x.2 < 2*q) :
    raw (back hq x) = x := by
  apply Prod.ext <;> simp only [raw,back] <;> omega

theorem liftStrip (hq : 0 < q) {s t : V} {p : Route V} (h : Walk (G q) s t p) :
    Walk (graph q) (back hq s) (back hq t) (p.map (backEdge hq)) ∧
    (p.map (backEdge hq)).map toRaw = p := by
  induction h with
  | nil => exact ⟨.nil _,rfl⟩
  | @step x y t p e _ ih =>
    have a := rightInv hq x e.1.le e.2.2.1
    have b := rightInv hq y (by rw [e.2.1]; exact e.1) e.2.2.2.1
    have edge : graph q (back hq x) (back hq y) := by unfold graph;rw [a,b];exact e
    refine ⟨.step edge ih.1,?_⟩
    simp only [List.map_cons,ih.2,toRaw,backEdge,a,b]

theorem lowerStrip {s t : Vertex q} {p : Route (Vertex q)} (h : Walk (graph q) s t p) :
    Walk (G q) (raw s) (raw t) (p.map toRaw) := by
  induction h with
  | nil => exact .nil _
  | step e _ ih => exact .step e ih

theorem transfer (π : Equiv.Perm (Fin q)) (hq : 0 < q) {s t : V} {p : Route V}
    (e : G q s t ∨ (s.1 ≤ 2*q+2 ∧ s.2 < 2*q ∧ t.1 ≤ 2*q+2 ∧ t.2 < 2*q))
    (h : Unique (G q) (price π) s t p) :
    Unique (graph q) (weight π) (back hq s) (back hq t) (p.map (backEdge hq)) := by
  have cond : s.1 ≤ 2*q+2 ∧ s.2 < 2*q ∧ t.1 ≤ 2*q+2 ∧ t.2 < 2*q := by
    unfold G at e; omega
  obtain ⟨walk,undo⟩ := liftStrip hq h.1
  refine ⟨walk,fun r hr ne => ?_⟩
  have rawWalk := lowerStrip hr
  rw [rightInv hq s cond.1 cond.2.1,rightInv hq t cond.2.2.1 cond.2.2.2] at rawWalk
  have eq (l : Route (Vertex q)) : cost (weight π) l = cost (price π) (l.map toRaw) := by
    rw [cost,cost,List.map_map];rfl
  rw [eq,eq,undo]
  apply h.2 _ rawWalk
  intro e'
  apply ne
  rw [e',List.map_map]
  have same : backEdge hq ∘ toRaw = id := by
    funext a
    exact Prod.ext (leftInv hq _) (leftInv hq _)
  rw [same,List.map_id]

def mark (p : Grid q) : Edge (Vertex q) :=
  ((⟨2*p.1.val,by omega⟩,p.2),(⟨2*p.1.val+1,by omega⟩,p.2))

def path (π : Equiv.Perm (Fin q)) (c : Square q) (t : ℕ) : Route (Vertex q) :=
  (route π c.2.val c.1.val t).map (backEdge (by have := c.1.isLt; omega))

def start (c : Square q) : Vertex q := (⟨0,by omega⟩,⟨c.2.val,by omega⟩)
def target (c : Square q) (b : Bool) : Vertex q :=
  (⟨2*q+1 + if b then 1 else 0,by split <;> omega⟩,⟨c.2.val+c.1.val,by omega⟩)

theorem pathUnique (π : Equiv.Perm (Fin q)) (c : Square q) (b : Bool) :
    Unique (graph q) (weight π) (start c) (target c b)
      (path π c (2*q+1 + if b then 1 else 0)) := by
  let t := 2*q+1 + if b then 1 else 0
  have a : t ≤ 2*q+2 := by unfold t;split <;> omega
  have u := reachLast π c.2.val c.1.val t (by omega) c.1.isLt.le (by unfold t;omega) a
  have hq : 0 < q := Nat.zero_lt_of_lt c.1.isLt
  have f := transfer π hq (.inr ⟨by simp,by dsimp;omega,a,by dsimp;omega⟩) u
  have s : raw (start c) = (0,c.2.val) := rfl
  have e : raw (target c b) = (t,c.2.val+c.1.val) := rfl
  rw [←s,←e,leftInv,leftInv] at f
  exact f

theorem countRaw (hq : 0 < q) (p : Grid q) (l : Route (Vertex q)) :
    (l.map toRaw).count (marker p.1.val p.2.val) = l.count (mark p) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have inj : Function.Injective (toRaw (q:=q)) :=
      Function.LeftInverse.injective (g:=backEdge hq) (fun e => Prod.ext (leftInv hq _) (leftInv hq _))
    have e : toRaw a = marker p.1.val p.2.val ↔ a = mark p := by change toRaw a = toRaw (mark p) ↔ _; exact inj.eq_iff
    simp only [List.map_cons,List.count_cons,beq_iff_eq,e,ih]

theorem pathEntry (π : Equiv.Perm (Fin q)) (c : Square q) (p : Grid q) (b : Bool) :
    ((path π c (2*q+1 + if b then 1 else 0)).count (mark p) : ℂ) = Minor.A π p c := by
  have hq : 0 < q := Nat.zero_lt_of_lt c.1.isLt
  let t := 2*q+1 + if b then 1 else 0
  have a : t ≤ 2*q+2 := by unfold t;split <;> omega
  have u := reachLast π c.2.val c.1.val t (by omega) c.1.isLt.le (by unfold t;omega) a
  rw [← countRaw hq]
  unfold path
  rw [(liftStrip hq u.1).2,countMarker]
  have lt : 2*p.1.val < t := by unfold t;omega
  change ((if 2*p.1.val < t ∧ p.2.val = c.2.val + countF π p.1.val c.1.val then 1 else 0 : ℕ):ℂ) = _
  simp [lt,Minor.A,Minor.F,countF]
#print axioms pathEntry
#print axioms pathUnique
end BitScale.Strip
namespace BitScale.Strip
open KleinSwap Finset Minor
variable {q : ℕ}

def pred (c : Square q) : Square q := (⟨c.1.val-1,by omega⟩,c.2)
def diag (c : Square q) : Edge (Vertex q) := (target (pred c) false,target c true)
def recovery (p : Grid q) (a : Route (Vertex q)) (e : Edge (Vertex q)) (b : Route (Vertex q)) : ℂ :=
  ((a.count (mark p)):ℂ) + (if e = mark p then 1 else 0) - ((b.count (mark p)):ℂ)

theorem diagValid (c : Square q) (d : 0 < c.1.val) : graph q (diag c).1 (diag c).2 := by
  unfold graph G
  simp only [diag,raw,target,pred,Bool.false_eq_true,↓reduceIte]
  simp only [true_and]; omega

theorem diagOther (c : Square q) (p : Grid q) : diag c ≠ mark p := by
  intro bad
  have eq := congrArg (fun e : Edge (Vertex q) => e.1.1.val) bad
  simp only [diag,target,mark,Bool.false_eq_true,↓reduceIte] at eq
  omega

theorem rRow (π : Equiv.Perm (Fin q)) (c : Square q) (d : 0 < c.1.val) :
    ∃ (s : Vertex q) (e : Edge (Vertex q)) (a b : Route (Vertex q)),
      graph q e.1 e.2 ∧ Unique (graph q) (weight π) s e.1 a ∧
      Unique (graph q) (weight π) s e.2 b ∧
      cost (weight π) b < cost (weight π) (a ++ [e]) ∧
      ∀ p : Grid q, recovery p a e b = Minor.R π p c := by
  let a := path π (pred c) (2*q+1)
  let b := path π c (2*q+2)
  have left : Unique (graph q) (weight π) (start c) (diag c).1 a := pathUnique π (pred c) false
  have right : Unique (graph q) (weight π) (start c) (diag c).2 b := pathUnique π c true
  have g := diagValid c d
  refine ⟨start c,diag c,a,b,g,left,right,right.2 _ (left.1.join (.step g (.nil _))) ?_,?_⟩
  · have last := walk π c.2.val c.1.val (by omega) c.1.isLt.le (2*q+1) (by omega)
    have pos : 0 < q := Nat.zero_lt_of_lt c.1.isLt
    have lastEq : b = path π c (2*q+1) ++
        [(target c false,target c true)] := by
      unfold b path
      rw [route,List.map_append,List.map_cons,List.map_nil]
      have final0 : Y π c.2.val c.1.val (2*q+1) = c.2.val + c.1.val := by
        rw [Y,full _ _ _ (by omega) c.1.isLt.le]
      have final1 : Y π c.2.val c.1.val (2*q+2) = c.2.val + c.1.val := by
        rw [Y,full _ _ _ (by omega) c.1.isLt.le]
      rw [final0,final1]
      congr 2
      exact Prod.ext (leftInv pos (target c false)) (leftInv pos (target c true))
    intro bad
    rw [lastEq] at bad
    have e := congrArg (fun z : Route (Vertex q) => z.reverse.head?) bad
    simp [diag,target,pred] at e
    omega
  · intro p
    have ha : (a.count (mark p):ℂ) = Minor.A π p (pred c) := pathEntry π (pred c) p false
    have hb : (b.count (mark p):ℂ) = Minor.A π p c := pathEntry π c p true
    unfold recovery
    rw [ha,hb,ite_eq_right (diagOther c p),add_zero]
    simp [Minor.R,pred,d]

theorem markInjective : Function.Injective (mark (q:=q)) := by
  intro p r h
  have l := congrArg (fun e : Edge (Vertex q) => e.1.1.val) h
  have g := congrArg (fun e : Edge (Vertex q) => e.1.2) h
  simp only [mark] at l g
  exact Prod.ext (Fin.ext (by omega)) g

theorem rowInjective :
    Function.Injective (fun c : Square q => (start c,diag c)) := by
  intro p r h
  have l := congrArg (fun e : Vertex q × Edge (Vertex q) => e.1.2.val) h
  have g := congrArg (fun e : Vertex q × Edge (Vertex q) => e.2.2.2.val) h
  simp only [start,diag,target] at l g
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext l)
#print axioms rRow
#print axioms rowInjective
#print axioms markInjective
end BitScale.Strip
