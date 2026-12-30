import ProjectedArray
namespace BitScale.Projected.Array
open KleinSwap hiding A B C
open BitScale BitScale.Projected.Prices Base Channel
variable {I D G H U : Type} [AddCommGroup I] [AddCommGroup G] [AddCommGroup H]
variable (T : ArrayData I D G H)

def Own (a : D) (i j : I) : Base I D → Prop
  | privateV k _ => k=i
  | signal k _ => k=j
  | final b k _ => a=b ∧ k=j
  | _ => False

def key (a : D) (i j : I) := exitKey (T.coords a i) (T.coords a (j-i))

theorem rigidExit (a : D) (i j y z : I) (hi : active T i j) (hy : active T y z)
    (eq : key T a i j = key T a y z) (r : Channel) (d : Base I D)
    (h : Own a y z d) (reach : reachable T i r d) : i=y ∧ j=z := by
  have col1 : T.coords a i + T.coords a (j-i) = T.coords a j := by simp
  have col2 : T.coords a y + T.coords a (z-y) = T.coords a z := by simp
  have allowed : T.coords a i = T.coords a y ∨ T.projected
      ((T.coords a y + T.coords a (z-y)).1 - (T.coords a i).1) := by
    rw [col2]
    cases d with
    | root | joint => exact h.elim
    | privateV k _ =>
      change k=y at h
      exact .inl (congrArg _ (reach.1.trans h))
    | signal k _ =>
      change k=z at h
      subst k;exact .inr (projectStep T _ _ a reach)
    | final b k _ =>
      obtain ⟨rfl,rfl⟩ := h
      exact .inr reach
  obtain ⟨rows,steps⟩ := uniqueExit T.noAverage le_rfl
    (T.projOK a _ hi) (T.projOK a _ hy) eq allowed
  exact ⟨(T.coords a).injective rows,
    (T.coords a).injective (by rw [←col1,←col2,rows,steps])⟩

theorem keyDisjoint (a : D) (i j y z : I) (hi : active T i j) (hy : active T y z)
    (eq : key T a i j = key T a y z) (d : Base I D)
    (h : Own a y z d) (g : Own a i j d) : i=y ∧ j=z := by
  have same : i=y ∨ j=z := by
    cases d with
    | root | joint => exact h.elim
    | privateV => exact .inl (Eq.trans (Eq.symm g) h)
    | signal => exact .inr (Eq.trans (Eq.symm g) h)
    | final => exact .inr (Eq.trans (Eq.symm g.2) h.2)
  rcases same with rfl|rfl
  · have e := keySameRow T.noAverage le_rfl (T.projOK a _ hi) (T.projOK a _ hy) eq
    exact ⟨rfl,sub_left_inj.mp ((T.coords a).injective e)⟩
  · have v : T.coords a i + T.coords a (j-i) = T.coords a y + T.coords a (j-y) := by simp
    have e := keySameColumn v eq
    exact ⟨(T.coords a).injective e.1,rfl⟩

structure Scheme (I D U : Type) where
  allowed : D → U → I → I → Base I D → Prop
  own : ∀ a u i j x, allowed a u i j x → Own a i j x
  charge : D → U → I → I → Base I D → ℤ

abbrev Site (I D G H U : Type) := Base I D ⊕ (D × U × G × H × H)
variable (S : Scheme I D U)

def offer (d : Base I D) (q : D × U × G × H × H) (c : ℤ) :=
  ∃ i j, active T i j ∧ key T q.1 i j = q.2.2 ∧ S.allowed q.1 q.2.1 i j d ∧
       c = S.charge q.1 q.2.1 i j d

inductive Aug : Site I D G H U → Site I D G H U → Prop
 | old (x y) : BaseArc T x y → Aug (.inl x) (.inl y)
 | last (x q) : (∃ c, offer T S x q c) → Aug (.inl x) (.inr q)

noncomputable def charge : Edge (Site I D G H U) → ℤ := by
  classical
  exact fun d => match d with
    | (.inl x,.inl y) => fee T (x,y)
    | (.inl x,.inr q) => if h : ∃ c, offer T S x q c then h.choose else 1
    | _ => 1

theorem feeUnique (a : D) (u : U) {i j : I} (act : active T i j) (x)
    (pa : S.allowed a u i j x) :
    charge T S (.inl x,.inr (a,u,key T a i j)) = S.charge a u i j x := by
  have h : ∃ c, offer T S x (a,u,key T a i j) c :=
    ⟨_,i,j,act,rfl,pa,rfl⟩
  unfold charge
  dsimp only
  rw [dite_eq_left h]
  obtain ⟨y,z,hy,k,o,e⟩ := h.choose_spec
  obtain ⟨rfl,rfl⟩ := keyDisjoint T a i j y z act hy k.symm x
    (S.own _ _ _ _ _ o) (S.own _ _ _ _ _ pa)
  exact e

def liftPath (p : Route (Base I D)) : Route (Site I D G H U) :=
  p.map (fun e => (.inl e.1,.inl e.2))

theorem liftWalk {x y p} (h : Walk (BaseArc T) x y p) :
    Walk (Aug T S) (.inl x) (.inl y) (liftPath p) := by
  induction h with
  | nil => exact .nil _
  | step e _ ih => exact .step (.old _ _ e) ih

theorem liftPrice (p) :
    cost (charge T S) (liftPath p) = cost (fee T) p := by
  simp [cost,liftPath,charge,List.map_map,Function.comp_def]

theorem decomposeSink {x : Base I D} {q : D × U × G × H × H}
    {p : Route (Site I D G H U)} (h : Walk (Aug T S) (.inl x) (.inr q) p) :
    ∃ d r, Walk (BaseArc T) x d r ∧ (∃ c, offer T S d q c) ∧
      p = liftPath r ++ [(.inl d,.inr q)] := by
  induction p generalizing x with
  | nil => cases h
  | cons e p ih =>
    cases h with
    | step arc tail =>
      cases arc with
      | old _ y g =>
        obtain ⟨d,r,walk,ok,eq⟩ := ih tail
        refine ⟨d,_,.step g walk,ok,?_⟩
        rw [eq]; rfl
      | last _ _ g =>
        cases tail with
        | nil => exact ⟨_,[],.nil _,g,rfl⟩
        | step e _ => cases e

theorem weakWinner (a : D) (u : U) {i j : I} (act : active T i j)
    (r : Channel) {x : Base I D} {p : Route (Base I D)} (path : Walk (BaseArc T) (root i r) x p)
    (eq : cost (fee T) p = potential T i r x) (accept : S.allowed a u i j x)
    (win : ∀ y, S.allowed a u i j y →
      potential T i r x + S.charge a u i j x ≤ potential T i r y + S.charge a u i j y) :
    Optimal (Aug T S) (charge T S) (.inl (root i r)) (.inr (a,u,key T a i j))
      (liftPath p ++ [(.inl x,.inr (a,u,key T a i j))]) := by
  constructor
  · exact (liftWalk T S path).join (.step (.last _ _ ⟨_,i,j,act,rfl,accept,rfl⟩) (.nil _))
  intro q hq
  obtain ⟨d,t,walk,⟨_,k,l,ak,ek,o,_⟩,rfl⟩ := decomposeSink T S hq
  have h := lower T i r walk ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := rigidExit T a i j k l act ak ek.symm r d (S.own _ _ _ _ _ o) h.1
  have cmp := win d o
  have b := h.2
  rw [show potential T i r (root i r) = 0 from rfl,zero_add] at b
  rw [cost_join,cost_join,liftPrice,liftPrice,eq]
  simp only [cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    feeUnique T S a u act x accept,feeUnique T S a u act d o] at *
  omega

theorem allDisplacements {i : I} {r : Channel} {a : D} {u : U} {z : G} {w : H} {p}
    (start : Walk (Aug T S) (.inl (root i r)) (.inr (a,u,z,(T.coords a i).2,w)) p) :
    ∃ x y, T.projected x ∧ T.projected y ∧ z = pr T a i + x + y := by
  obtain ⟨d,t,walk,⟨_,k,l,act,eq,o,_⟩,_⟩ := decomposeSink T S start
  have h := (lower T i r walk ⟨rfl,rfl⟩).1
  have b := S.own _ _ _ _ _ o
  have step := projectStep T k l a act
  have e := (Prod.mk.inj eq).1
  change (T.coords a k).1+(T.coords a (l-k)).1+(T.coords a (l-k)).1 = z at e
  rw [map_sub,Prod.fst_sub,add_sub_cancel] at e
  have e' : pr T a l + (pr T a l - pr T a k) = z := e
  have g : T.projected (pr T a l - pr T a i) := by
    cases d with
    | root | joint => exact b.elim
    | privateV m _ =>
      have row : i=k := Eq.trans h.1 b
      rw [row];exact step
    | signal m _ =>
      change m=l at b
      subst m;exact projectStep T _ _ _ h
    | final d m _ =>
      obtain ⟨rfl,rfl⟩ := b
      exact h
  exact ⟨_,_,g,step,by rw [add_sub_cancel];exact e'.symm⟩

#print axioms feeUnique
#print axioms weakWinner
#print axioms allDisplacements
end BitScale.Projected.Array
