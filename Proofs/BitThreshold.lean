import BitLower
import BitUpper
import BitWeak
namespace BitScale.WeakRect
open KleinSwap
variable {a b : ℕ}
theorem monotonicity {s t : V a b} {p : Route (V a b)} (h : Walk graph s t p) :
    stage s ≤ stage t := by
  induction h with
  | nil => exact le_rfl
  | step e _ ih => have := levels e; omega

theorem cycleStep {s t : V a b} {p : Route (V a b)} (h : Walk graph s t p)
    (eq : stage s = stage t) : ∀ e ∈ p, cy e.1 e.2 := by
  induction h with
  | nil => simp
  | @step x y z l edge tail ih =>
    have up := monotonicity tail
    have rel := levels edge
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · rcases edge with strict | cyc
      · unfold G at strict
        omega
      · exact cyc
    · exact ih (by omega) e he

theorem soleCycle {s : V a b} {p : Route (V a b)}
    (loop : Walk graph s s p) (nonempty : p ≠ []) (simple : (p.map Prod.fst).Nodup) :
    ∃ u, cy s u ∧ p = [(s,u),(u,s)] := by
  have allC := cycleStep loop rfl
  generalize eq : s = t at loop
  cases loop with
  | nil => contradiction
  | @step x y z l e tail =>
    subst t
    have c : cy s y := allC (s,y) (by simp)
    refine ⟨y,c,?_⟩
    have ne : s ≠ y := by rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [initV]
    cases tail with
    | nil => contradiction
    | @step _ u _ m _ tail =>
      have d : cy y u := allC (y,u) (by simp)
      have back : s = u := by
        rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [cy,initV] at d <;> exact d.symm
      subst u
      cases tail with
      | nil => rfl
      | step _ _ => simp at simple
#print axioms soleCycle
end BitScale.WeakRect



namespace BitScale.Padding
open KleinSwap
variable {α β : Type} {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {G : α → α → Prop} {s t : α} {p : Route α}

def pad (f : α ↪ β) (G : α → α → Prop) (x y : β) :=
  ∃ u v, x = f u ∧ y = f v ∧ G u v

def push (f : α ↪ β) (p : Route α) := p.map (Prod.map f f)
def pullPrice (f : α ↪ β) (w : Edge β → R) := fun e : Edge α => w (f e.1,f e.2)

theorem lift (f : α ↪ β) (w : Walk G s t p) : Walk (pad f G) (f s) (f t) (push f p) := by
  induction w with
  | nil => exact .nil _
  | @step x u y p e _ ih => exact .step ⟨x,u,rfl,rfl,e⟩ ih

theorem reflect (f : α ↪ β) {r : Route β} (w : Walk (pad f G) (f s) (f t) r) :
    ∃ p, Walk G s t p ∧ r = push f p := by
  induction r generalizing s with
  | nil =>
    have e : f s = f t := by
      have eq {x y : β} (walk : Walk (pad f G) x y []) : x = y := by cases walk; rfl
      exact eq w
    have eq := f.injective e
    subst t
    exact ⟨[],.nil _,rfl⟩
  | cons e r ih =>
    generalize h : f s = a at w
    cases w with
    | step edge tail =>
      obtain ⟨x,y,rfl,rfl,g⟩ := edge
      have e := f.injective h
      subst x
      obtain ⟨p,u,rfl⟩ := ih tail
      exact ⟨_,.step g u,rfl⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem costEq (f : α ↪ β) (z : Edge β → R) (p : Route α) :
    cost z (push f p) = cost (pullPrice f z) p := by
  simp only [cost,push,List.map_map]; rfl

omit [IsStrictOrderedRing R] in
theorem preserved (f : α ↪ β) (z : Edge β → R) (strict : Bool) :
    Meets strict (pad f G) z (f s) (f t) (push f p) ↔ Meets strict G (pullPrice f z) s t p := by
  have inj : Function.Injective (push f) := by
    apply List.map_injective_iff.mpr
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simp at h
    exact Prod.ext h.1 h.2
  have walks : Walk (pad f G) (f s) (f t) (push f p) ↔ Walk G s t p := by
    constructor
    · intro w
      obtain ⟨q,h,e⟩ := reflect f w
      rw [inj e]
      exact h
    · exact lift f
  cases strict
  · change Optimal _ _ _ _ _ ↔ Optimal _ _ _ _ _
    constructor
    · rintro ⟨h,b⟩
      refine ⟨walks.mp h,fun q hq => ?_⟩
      simpa only [costEq] using b _ (lift f hq)
    · rintro ⟨h,b⟩
      refine ⟨walks.mpr h,fun q hq => ?_⟩
      obtain ⟨r,hr,rfl⟩ := reflect f hq
      rw [costEq,costEq]; exact b r hr
  · change Unique _ _ _ _ _ ↔ Unique _ _ _ _ _
    constructor
    · rintro ⟨h,b⟩
      refine ⟨walks.mp h,fun q hq ne => ?_⟩
      simpa only [costEq] using b _ (lift f hq) (fun e => ne (inj e))
    · rintro ⟨h,b⟩
      refine ⟨walks.mpr h,fun q hq ne => ?_⟩
      obtain ⟨r,hr,rfl⟩ := reflect f hq
      rw [costEq,costEq]; exact b r hr (fun e => ne (congrArg _ e))

noncomputable def embed [Fintype α] {n : ℕ} (size : Fintype.card α ≤ n) : α ↪ Fin n where
  toFun := fun x => Fin.castLE size (Fintype.equivFin α x)
  inj' := by
    intro x y e
    apply (Fintype.equivFin α).injective
    have eq := congrArg (@Fin.val n) e
    exact Fin.ext eq
end BitScale.Padding



namespace BitScale.Padding
open KleinSwap
variable {α β I : Type} {n p : ℕ}

def Hard (p n : ℕ) (strict : Bool) (G : Fin n → Fin n → Prop) :=
  ∃ (I : Type) (_ : Fintype I) (root : I → Fin n) (H : I → Fin n → Fin n → Prop),
    Fintype.card I ≤ p ∧
    (∃ w : Edge (Fin n) → ℝ, (∀ x y, G x y → 0 < w (x,y)) ∧
      ∀ i v t, H i v t → Meets strict G w (root i) t (Two (root i) v t)) ∧
    ∀ (z : Edge (Fin n) → ℤ) bits, Fits G z bits →
      (∀ i v t, H i v t → Meets strict G z (root i) t (Two (root i) v t)) →
      p*n ≤ 65536*bits

theorem transfer [Nonempty α] [Fintype I] (f : α ↪ Fin n) (G : α → α → Prop)
    (strict : Bool) (root : I → α) (H : I → α → α → Prop)
    (num : Fintype.card I ≤ p)
    (witness : ∃ w : Edge α → ℝ, (∀ x y, G x y → 0 < w (x,y)) ∧
      ∀ i v t, H i v t → Meets strict G w (root i) t (Two (root i) v t))
    (lower : ∀ (z : Edge α → ℤ) bits, Fits G z bits →
      (∀ i v t, H i v t → Meets strict G z (root i) t (Two (root i) v t)) →
      p*n ≤ 65536*bits) : Hard p n strict (pad f G) := by
  classical
  let req := fun i x y => ∃ a b, x = f a ∧ y = f b ∧ H i a b
  refine ⟨I,inferInstance,fun i => f (root i),req,num,?_,?_⟩
  · obtain ⟨w,pos,ok⟩ := witness
    let inv := Function.invFun f
    have idf : Function.LeftInverse inv f := Function.leftInverse_invFun f.injective
    let z := fun e : Edge (Fin n) => w (inv e.1,inv e.2)
    have eq : pullPrice f z = w := by
      funext e
      simp [pullPrice,z,idf _]
    refine ⟨z,?_,?_⟩
    · rintro _ _ ⟨a,b,rfl,rfl,g⟩
      simpa [z,idf _] using pos a b g
    · rintro i _ _ ⟨a,b,rfl,rfl,h⟩
      exact (preserved (G:=G) (p:=Two (root i) a b) f z strict).mpr
        (by rw [eq]; exact ok i a b h)
  · intro z bits fit sol
    apply lower (pullPrice f z) bits (fun x y e => fit _ _ ⟨x,y,rfl,rfl,e⟩)
    intro i v t h
    exact (preserved f z strict).mp (sol i (f v) (f t) ⟨v,t,rfl,rfl,h⟩)

def ThreeLayers (G : Fin n → Fin n → Prop) :=
  ∃ L : Fin n → ℕ, (∀ v, L v ≤ 2) ∧ ∀ x y, G x y → L y = L x + 1

def OnlyTwoCycle (G : Fin n → Fin n → Prop) :=
  ∃ x y, x ≠ y ∧ G x y ∧ G y x ∧
    ∀ s p, Walk G s s p → p ≠ [] → (p.map Prod.fst).Nodup →
      p = [(x,y),(y,x)] ∨ p = [(y,x),(x,y)]

theorem exactStrict (n p : ℕ) (hn : 256 ≤ n) (hp : 3 ≤ p) (hpn : p ≤ n) :
    ∃ G, ThreeLayers G ∧ Hard p n true G := by
  obtain ⟨a,b,sz,num,H,ok,lb⟩ := Rect.strictRequestLower n p hn hp hpn
  let f := embed sz
  let _ : Nonempty (Rect.V a b) := ⟨Rect.initial⟩
  refine ⟨pad f Rect.G,?_,transfer f Rect.G true (fun i : Rect.R a × Fin 3 => Rect.root i.1 i.2) H num ok lb⟩
  refine ⟨fun v => Rect.stage (Function.invFun f v),?_,?_⟩
  · intro v
    dsimp only
    rcases Function.invFun f v with _|_|_ <;> simp [Rect.stage]
  · rintro _ _ ⟨a,b,rfl,rfl,g⟩
    dsimp only
    rw [Function.leftInverse_invFun f.injective a,Function.leftInverse_invFun f.injective b]
    exact g

theorem exactWeak (n p : ℕ) (hn : 256 ≤ n) (hp : 3 ≤ p) (hpn : p ≤ n) :
    ∃ G, OnlyTwoCycle G ∧ Hard p n false G := by
  obtain ⟨a,b,sz,num,H,ok,lb⟩ := WeakRect.weakRequestLower n p hn hp hpn
  let f := embed sz
  let _ : Nonempty (WeakRect.V a b) := ⟨WeakRect.initial 0⟩
  refine ⟨pad f WeakRect.graph,?_,transfer f WeakRect.graph false (fun i : WeakRect.R a × Fin 3 => WeakRect.root i.1 i.2) H num ok lb⟩
  refine ⟨f (WeakRect.initV 0),f (WeakRect.initV 1),?_,
    ⟨_,_,rfl,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩,⟨_,_,rfl,rfl,.inr (.inr ⟨rfl,rfl⟩)⟩,?_⟩
  · intro eq
    have := f.injective eq
    simp [WeakRect.initV] at this
  · intro s p loop ne simple
    have src : ∃ x, s = f x := by
      cases loop with
      | nil => contradiction
      | step e _ => obtain ⟨x,y,h,_⟩ := e; exact ⟨x,h⟩
    obtain ⟨x,rfl⟩ := src
    obtain ⟨q,h,rfl⟩ := reflect f loop
    have nq : q ≠ [] := by intro e; subst q; exact ne rfl
    have sq : (q.map Prod.fst).Nodup := by
      apply List.Nodup.of_map f
      simpa only [push,List.map_map,Function.comp_def,Prod.map_fst] using simple
    obtain ⟨u,g,rfl⟩ := WeakRect.soleCycle h nq sq
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl rfl
    · exact .inr rfl
#print axioms exactStrict
#print axioms exactWeak
end BitScale.Padding



namespace BitScale
open KleinSwap Padding

/-- A single demand from one root suffices for the logarithmic lower bound.
The witness has positive real lengths and the demand is uniquely shortest. -/
def SmallWitness (n : ℕ) :=
  ∃ (G : Fin n → Fin n → Prop) (s t : Fin n) (path : Route (Fin n))
    (w : Edge (Fin n) → ℝ),
    (∀ u v, G u v → 0 < w (u,v)) ∧
    (∀ strict, Meets strict G w s t path) ∧
    ∀ bits W, Fits G W bits → ∀ strict, Meets strict G W s t path →
      (if strict then n else n-1).log2 + 1 ≤ bits

theorem smallWitness (n : ℕ) (hn : 3 ≤ n) : SmallWitness n := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨s,t,q,w,pos,win,bound⟩ := smallRootLower m (by omega)
    let z := fun e => (w e : ℝ)
    have c (l : Route (Fin (m+1))) : cost z l = ((cost w l:ℤ):ℝ) := by
      induction l with
      | nil => simp [cost]
      | cons x xs ih => simp [cost,z] at ih ⊢; exact ih
    have unique : Unique (shortFin m) z s t q := by
      refine ⟨win.1,fun l h ne => ?_⟩
      rw [c,c]
      exact_mod_cast win.2 l h ne
    refine ⟨shortFin m,s,t,q,z,?_,?_,bound⟩
    · intro u v e
      unfold z
      exact_mod_cast pos u v e
    · intro strict
      cases strict
      · exact (uniqueByOpt.mp unique).1
      · exact unique

/-- Theorem 1.1 in explicit finite bounds. A list of roots allows repetitions.
Each upper bound preserves the full profile, for weak and strict requests together.
The lower bound families use at most p roots and exactly n vertices. -/
theorem theorem11 (n p : ℕ) (hn : 256 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n) :
    (∀ (G : Fin n → Fin n → Prop) (w : Edge (Fin n) → ℝ)
       (root : Fin p → Fin n), (∀ u v, G u v → 0 < w (u,v)) →
       ∃ W, Fits G W (if p ≤ 2 then n.log2+1 else 3*(p*n)+2) ∧
         ∀ i strict t path,
           Meets strict G w (root i) t path ↔ Meets strict G W (root i) t path) ∧
    (p ≤ 2 → SmallWitness n) ∧
    (3 ≤ p →
      (∃ G, ThreeLayers G ∧ Hard p n true G) ∧
      (∃ G, OnlyTwoCycle G ∧ Hard p n false G)) := by
  refine ⟨?_,fun _ => smallWitness n (by omega),
    fun high => ⟨exactStrict n p hn high hpn,exactWeak n p hn high hpn⟩⟩
  intro G w root pos
  split
  · rename_i low
    let x : Fin p := ⟨0,hp⟩
    let y : Fin p := ⟨p-1,by omega⟩
    obtain ⟨W,fit,keep⟩ := smallRootUpper G w (root x) (root y) pos
    refine ⟨W,fit,fun i => keep (root i) ?_⟩
    have e : i = x ∨ i = y := by
      by_cases g : i.val = 0
      · exact .inl (Fin.ext g)
      · exact .inr (Fin.ext (show i.val = p-1 by omega))
    rcases e with rfl|rfl <;> simp
  · exact generalRootUpper G w root pos
#print axioms theorem11
end BitScale
