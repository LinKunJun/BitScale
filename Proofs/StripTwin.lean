import StripTransfer
namespace BitScale.Strip
open KleinSwap Finset Minor
abbrev Twin (q : ℕ) := Fin (2*q+1) × Fin (2*q) × Bool
variable {q : ℕ}

theorem twinCount (q : ℕ) : Fintype.card (Twin q) + 4*q = 8*q*(q+1) := by
  simp only [Twin,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

def base (x : Twin q) : Vertex q :=
  (⟨if x.1.val = 0 ∧ x.2.2 then 2*q+1 else x.1.val,by split <;> omega⟩,x.2.1)
def paint (c : Bool) (x : Vertex q) : Twin q :=
  if x.1.val = 0 then (⟨0,by omega⟩,x.2,false)
  else if h : 2*q < x.1.val then (⟨0,by omega⟩,x.2,true)
  else (⟨x.1.val,by omega⟩,x.2,c)
def paintEdge (c : Bool) (e : Edge (Vertex q)) := (paint c e.1,paint c e.2)
def baseEdge (e : Edge (Twin q)) := (base e.1,base e.2)

theorem base_le (x : Twin q) : (base x).1.val ≤ 2*q+1 := by
  simp only [base];split <;> omega

theorem basePaint (c : Bool) (x : Vertex q) (h : x.1.val ≤ 2*q+1) :
    base (paint c x) = x := by
  unfold paint
  split
  · rename_i e
    apply Prod.ext
    · apply Fin.ext; simp [base,e]
    · rfl
  split
  · apply Prod.ext
    · apply Fin.ext; simp [base];omega
    · rfl
  · rename_i a b
    apply Prod.ext
    · apply Fin.ext; simp [base,a]
    · rfl

theorem interiorPaint (x : Vertex q) (lo : 0 < x.1.val) (hi : x.1.val ≤ 2*q) (c : Bool) :
    (paint c x).2.2 = c := by simp [paint,lo.ne',not_lt.mpr hi]

theorem capPaint (x : Vertex q) (h : x.1.val=0 ∨ x.1.val=2*q+1) (c d : Bool) :
    paint c x = paint d x := by unfold paint;split; rfl;split; rfl;omega

def mono (c : Bool) (v : Twin q) := paint c (base v) = v
def twinG (q : ℕ) (x y : Twin q) := graph q (base x) (base y) ∧ ∃ c, mono c x ∧ mono c y
def twinW (π : Equiv.Perm (Fin q)) (e : Edge (Twin q)) := weight π (baseEdge e)

theorem twinTopo {x y : Twin q} (h : twinG q x y) : (base x).1.val < (base y).1.val :=
  topo h.1
theorem go (c : Bool) {a b : Vertex q} {p : Route (Vertex q)}
    (path : Walk (graph q) a b p) (endOk : b.1.val ≤ 2*q+1) :
    a.1.val ≤ 2*q+1 ∧
    Walk (twinG q) (paint c a) (paint c b) (p.map (paintEdge c)) ∧
    (p.map (paintEdge c)).map baseEdge = p := by
  induction path with
  | nil => exact ⟨endOk,.nil _,rfl⟩
  | @step x y z l e _ ih =>
    obtain ⟨m,r,b⟩ := ih endOk
    have k := le_trans (topo e).le m
    have dx := basePaint c x k
    have dy := basePaint c y m
    have g : twinG q (paint c x) (paint c y) :=
      ⟨by rw [dx,dy];exact e,c,by unfold mono;rw [dx],by unfold mono;rw [dy]⟩
    exact ⟨k,.step g r,by simp only [List.map_cons,b,baseEdge,paintEdge,dx,dy]⟩

theorem drop {a b : Twin q} {p : Route (Twin q)} (h : Walk (twinG q) a b p) :
    Walk (graph q) (base a) (base b) (p.map baseEdge) := by
  induction h with
  | nil => exact .nil _
  | step e _ ih => exact .step e.1 ih

theorem oneColor {a b : Twin q} {p : Route (Twin q)}
    (path : Walk (twinG q) a b p) (ne : p ≠ []) :
    ∃ c, mono c a ∧ mono c b ∧ (p.map baseEdge).map (paintEdge c) = p := by
  induction path with
  | nil => exact (ne rfl).elim
  | @step x y z l e tail ih =>
    obtain ⟨c,mx,my⟩ := e.2
    cases tail with
    | nil =>
      exact ⟨c,mx,my,by simp only [List.map_cons,List.map_nil]; rw [show paintEdge c (baseEdge (x,y)) = (x,y) from Prod.ext mx my]⟩
    | @step _ u _ g f _ =>
      obtain ⟨d,dy,dz,eq⟩ := ih (List.cons_ne_nil _ _)
      have lo : 0 < (base y).1.val := Nat.zero_lt_of_lt (twinTopo e)
      have hi : (base y).1.val ≤ 2*q := by have := twinTopo f; have := base_le u;omega
      have same : c=d := by
        rw [← interiorPaint _ lo hi c, ← interiorPaint _ lo hi d]
        unfold mono at my dy
        rw [my,dy]
      subst d
      refine ⟨c,mx,dz,?_⟩
      change paintEdge c (baseEdge (x,y)) :: _ = _
      rw [show paintEdge c (baseEdge (x,y)) = (x,y) from Prod.ext mx my]
      exact congrArg (List.cons (x,y)) eq

theorem twinCost (π : Equiv.Perm (Fin q)) (p : Route (Twin q)) :
    cost (twinW π) p = cost (weight π) (p.map baseEdge) := by
  rw [cost,cost,List.map_map];rfl

theorem twinOptimal (π : Equiv.Perm (Fin q)) (c : Bool)
    {x y : Vertex q} {p : Route (Vertex q)} (u : Unique (graph q) (weight π) x y p)
    (h : y.1.val ≤ 2*q+1) :
    BitScale.Optimal (twinG q) (twinW π) (paint c x) (paint c y) (p.map (paintEdge c)) ∧
    ∀ r, BitScale.Optimal (twinG q) (twinW π) (paint c x) (paint c y) r → r.map baseEdge = p := by
  obtain ⟨k,walk,eq⟩ := go c u.1 h
  have proj {r} (hr : Walk (twinG q) (paint c x) (paint c y) r) :
      Walk (graph q) x y (r.map baseEdge) := by
    have f := drop hr
    rw [basePaint c x k,basePaint c y h] at f
    exact f
  constructor
  · refine ⟨walk,fun r hr => ?_⟩
    rw [twinCost,twinCost,eq]
    exact (BitScale.uniqueByOpt.mp u).1.2 _ (proj hr)
  · intro r hr
    by_contra ne
    have b := hr.2 _ walk
    rw [twinCost,twinCost,eq] at b
    exact (not_lt.mpr b) (u.2 _ (proj hr.1) (Ne.symm ne))
#print axioms twinOptimal
#print axioms oneColor
end BitScale.Strip

namespace BitScale.Strip
open KleinSwap Finset Minor BitScale
variable {q : ℕ}

theorem twinUnique (π : Equiv.Perm (Fin q)) (c : Bool)
    {x y : Vertex q} {p : Route (Vertex q)} (u : Unique (graph q) (weight π) x y p)
    (src : x.1.val=0) (lo : 0 < y.1.val) (hi : y.1.val ≤ 2*q) :
    Unique (twinG q) (twinW π) (paint c x) (paint c y) (p.map (paintEdge c)) := by
  have endOk : y.1.val ≤ 2*q+1 := by omega
  obtain ⟨o,eq⟩ := twinOptimal π c u endOk
  refine uniqueByOpt.mpr ⟨o,fun r hr => ?_⟩
  have proj := eq r hr
  have ne : r ≠ [] := by
    intro e
    have t := hr.1
    rw [e] at t
    have same {a b : Twin q} (walk : Walk (twinG q) a b []) : a=b := by cases walk; rfl
    have h := congrArg base (same t)
    rw [basePaint c x (by omega),basePaint c y endOk] at h
    subst x;omega
  obtain ⟨d,_,md,back⟩ := oneColor hr.1 ne
  unfold mono at md
  rw [basePaint c y endOk] at md
  have same : d=c := by rw [← interiorPaint _ lo hi d,← interiorPaint _ lo hi c,md]
  rw [proj,same] at back
  exact back

def internalEdge (p : Grid q) : Edge (Twin q) := paintEdge true (mark p)
def finalMark (c : Square q) : Grid q :=
  (⟨q,by omega⟩,⟨c.2.val + c.1.val,by omega⟩)
def before (c : Square q) : Vertex q := (mark (finalMark c)).1
def last (c : Square q) := internalEdge (finalMark c)
def prefixPath (π : Equiv.Perm (Fin q)) (c : Square q) :=
  (path π c (2*q)).map (paintEdge true)
def firstPath (π : Equiv.Perm (Fin q)) (c : Square q) :=
  (path π c (2*q+1)).map (paintEdge false)
def twinRoot (c : Square q) := paint true (start c)

theorem lastSplit (π : Equiv.Perm (Fin q)) (c : Square q) :
    path π c (2*q+1) = path π c (2*q) ++ [mark (finalMark c)] := by
  have hq : 0 < q := Nat.zero_lt_of_lt c.1.isLt
  unfold path
  rw [route,List.map_append,List.map_cons,List.map_nil]
  have e (i : ℕ) (hi : 2*q ≤ i) : Y π c.2.val c.1.val i = c.2.val + c.1.val := by
    rw [Y,full _ _ _ (by omega) c.1.isLt.le]
  rw [e _ le_rfl,e _ (by omega)]
  congr 2
  exact Prod.ext (leftInv hq (before c)) (leftInv hq (target c false))
theorem prefixUnique (π : Equiv.Perm (Fin q)) (c : Square q) :
    Unique (twinG q) (twinW π) (twinRoot c) (last c).1 (prefixPath π c) := by
  have hq : 0 < q := Nat.zero_lt_of_lt c.1.isLt
  have op : Unique (graph q) (weight π) (start c) (before c) (path π c (2*q)) := by
    have u := reachLast π c.2.val c.1.val (2*q) (by omega) c.1.isLt.le le_rfl (by omega)
    have f := transfer π hq (.inr ⟨by simp,by dsimp;omega,by dsimp;omega,by dsimp;omega⟩) u
    have s : raw (start c) = (0,c.2.val) := rfl
    have e : raw (before c) = (2*q,c.2.val+c.1.val) := rfl
    rw [←s,←e,leftInv,leftInv] at f
    exact f
  exact twinUnique π true op rfl (by change 0 < 2*q;omega) le_rfl

theorem truePath (π : Equiv.Perm (Fin q)) (c : Square q) :
    Optimal (twinG q) (twinW π) (twinRoot c) (last c).2 (prefixPath π c ++ [last c]) := by
  have h := (twinOptimal π true (pathUnique π c false) le_rfl).1
  simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero] at h
  rw [lastSplit,List.map_append] at h
  exact h

theorem firstOptimal (π : Equiv.Perm (Fin q)) (c : Square q) :
    Optimal (twinG q) (twinW π) (twinRoot c) (last c).2 (firstPath π c) := by
  have h := (twinOptimal π false (pathUnique π c false) le_rfl).1
  rw [capPaint (start c) (.inl rfl) false true,capPaint (target c false) (.inr rfl) false true] at h
  exact h

theorem tight (π : Equiv.Perm (Fin q)) (c : Square q) :
    cost (twinW π) (prefixPath π c) + twinW π (last c) = cost (twinW π) (firstPath π c) := by
  have a := truePath π c
  have b := firstOptimal π c
  have e := le_antisymm (a.2 _ b.1) (b.2 _ a.1)
  rw [cost_join] at e
  simpa [cost] using e
#print axioms tight
#print axioms prefixUnique
end BitScale.Strip

namespace BitScale.Strip
open KleinSwap Minor BitScale
variable {q : ℕ}
theorem recoverMark (p : Grid q) : baseEdge (internalEdge p) = mark p := by
  have e := markValid p
  exact Prod.ext (basePaint true _ (by simp [mark];omega)) (basePaint true _ (by simp [mark];omega))

theorem sideUnique {x y : Vertex q} (g : graph q x y) (h : y.1.val ≤ 2*q+1)
    (c d : Bool) (eq : paintEdge c (x,y) = paintEdge d (x,y)) : c = d := by
  have qpos : 0 < q := by have := x.2.isLt;omega
  have st := (stepOrd g).1
  by_cases e : x.1.val = 0
  · have a := interiorPaint y (by omega) (by omega)
    rw [← a c, ← a d, (Prod.mk.inj eq).2]
  · have a := interiorPaint x (by omega) (by omega)
    rw [← a c, ← a d, (Prod.mk.inj eq).1]

theorem markRecover (p : Grid q) (c : Bool) {x y : Vertex q} {l}
    (walk : Walk (graph q) x y l) (bound : y.1.val ≤ 2*q+1) :
    (l.map (paintEdge c)).count (internalEdge p) = if c then l.count (mark p) else 0 := by
  induction walk with
  | nil => simp
  | @step x y z l e tail ih =>
    have by' : y.1.val ≤ 2*q+1 := (go c tail bound).1
    have bx : x.1.val ≤ 2*q+1 := (topo e).le.trans by'
    have eq : paintEdge c (x,y) = internalEdge p ↔ (x,y) = mark p ∧ c = true := by
      constructor
      · intro h
        have r := congrArg baseEdge h
        rw [recoverMark] at r
        have same : (x,y) = mark p := by simpa only [baseEdge,paintEdge,basePaint c x bx,basePaint c y by'] using r
        unfold internalEdge at h
        rw [←same] at h
        exact ⟨same,sideUnique e by' c true h⟩
      · rintro ⟨g,rfl⟩;rw [g];rfl
    simp only [List.map_cons,List.count_cons,beq_iff_eq,eq,ih bound]
    cases c <;> simp

theorem twinRecovery (π : Equiv.Perm (Fin q)) (c : Square q) (p : Grid q) :
    ((prefixPath π c).count (internalEdge p):ℂ) +
    (if last c = internalEdge p then 1 else 0) -
    ((firstPath π c).count (internalEdge p):ℂ) = Minor.A π p c := by
  have g : Walk (graph q) (start c) (target c false) (path π c (2*q+1)) :=
    (pathUnique π c false).1
  have l := markRecover p true g le_rfl
  have r := markRecover p false g le_rfl
  have a : ((path π c (2*q+1)).count (mark p):ℂ) = Minor.A π p c := pathEntry π c p false
  simp only [↓reduceIte,Bool.false_eq_true] at l r
  rw [←a,←l]
  unfold firstPath
  rw [r, lastSplit,List.map_append,List.count_append,List.map_cons,List.map_nil,List.count_singleton]
  simp only [prefixPath, last,internalEdge,beq_iff_eq,Nat.cast_add,Nat.cast_zero,sub_zero]
  split <;> rename_i e <;> simp [e]

#print axioms twinRecovery
end BitScale.Strip

namespace BitScale.Strip
open KleinSwap Minor BitScale
variable {q : ℕ}

def secondEntry (e : Edge (Twin q)) : ℤ :=
  if (base e.1).1.val = 0 ∧ e.2.2.2 then 1 else 0

theorem entryClass {v u : Vertex q} {l : Route (Vertex q)}
    (w : Walk (graph q) v u l) (c : Bool) :
    cost secondEntry (l.map (paintEdge c)) =
      if v.1.val=0 ∧ c ∧ l ≠ [] then 1 else 0 := by
  induction w with
  | nil => simp [cost]
  | @step x y z p e w ih =>
    have t := (stepOrd e).1
    have k : 0 < q := by have := x.2.isLt;omega
    have b : y.1.val ≠ 0 := by omega
    rw [ite_eq_right (by simp [b] : ¬(y.1.val=0 ∧ c = true ∧ p ≠ []))] at ih
    change secondEntry (paintEdge c (x,y)) + cost secondEntry (p.map (paintEdge c)) = _
    rw [ih,add_zero]
    have xbound : x.1.val ≤ 2*q+1 := by omega
    simp only [secondEntry,paintEdge,basePaint c x xbound,List.cons_ne_nil,ne_eq,
      not_false_eq_true,and_true]
    by_cases i : x.1.val=0
    · rw [interiorPaint y (by omega) (by omega)]
    · simp [i]

theorem selectFirst (π : Equiv.Perm (Fin q)) (c : Square q) :
    Optimal (twinG q) (twinW π) (twinRoot c) (last c).2 (firstPath π c) ∧
    ∀ l, Optimal (twinG q) (twinW π) (twinRoot c) (last c).2 l →
      firstPath π c ≠ l → cost secondEntry (firstPath π c) < cost secondEntry l := by
  refine ⟨firstOptimal π c,?_⟩
  intro l hl ne
  let u := path π c (2*q+1)
  have win : Unique (graph q) (weight π) (start c) (target c false) u := pathUnique π c false
  have h := (twinOptimal π true win le_rfl).2 l hl
  have non : u ≠ [] := by unfold u; rw [lastSplit];simp
  obtain ⟨d,_,_,r⟩ := oneColor hl.1 (fun e => non (by rw [←h,e];rfl))
  rw [h] at r
  have dd : d=true := by cases d;exact (ne r).elim;rfl
  rw [dd] at r
  change cost secondEntry (u.map (paintEdge false)) < _
  rw [←r,entryClass win.1,entryClass win.1]
  simp [start,non]

theorem markTwinInj : Function.Injective (internalEdge (q:=q)) := by
  intro a b h
  exact markInjective ((recoverMark a).symm.trans ((congrArg baseEdge h).trans (recoverMark b)))

theorem twinIndices : Function.Injective (fun i : Square q => (twinRoot i,last i)) := by
  intro a b e
  have f := congrArg (fun x : Twin q × Edge (Twin q) => x.1.2.1.val) e
  have g := congrArg (fun x : Twin q × Edge (Twin q) => (baseEdge x.2).1.2.val) e
  change (baseEdge (internalEdge (finalMark a))).1.2.val =
    (baseEdge (internalEdge (finalMark b))).1.2.val at g
  rw [recoverMark,recoverMark] at g
  have eq : a.2.val = b.2.val := by simpa [twinRoot,paint,start] using f
  simp only [mark,finalMark] at g
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext eq)
#print axioms selectFirst
#print axioms twinIndices
end BitScale.Strip
