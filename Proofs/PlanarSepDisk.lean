import PlanarSep
namespace Boundary.Disk
open KleinSwap BitScale

abbrev Point := ℝ × ℝ
def Unit (x : ℝ) := 0 ≤ x ∧ x ≤ 1
def Square (p : Point) := Unit p.1 ∧ Unit p.2

/-- Two-dimensional Poincaré–Miranda theorem, with weak opposite-face
signs. This is a *parameter*, not an axiom. For the classical theorem see
A. Cañada et al., https://www.ugr.es/~acanada/excursiones/bolzanosistemas.pdf
section on Poincaré–Miranda. Our functions are continuous on the plane,
so the theorem applies by restriction to the unit square. -/
def Miranda : Prop :=
  ∀ f g : Point → ℝ, Continuous f → Continuous g →
    (∀ t, Unit t → f (0,t) ≤ 0) → (∀ t, Unit t → 0 ≤ f (1,t)) →
    (∀ t, Unit t → g (t,0) ≤ 0) → (∀ t, Unit t → 0 ≤ g (t,1)) →
    ∃ p, Square p ∧ f p = 0 ∧ g p = 0

/-- Curves are extended continuously outside of [0,1]; their image
restriction only applies within that interval. -/
def Connect (P : Point → Prop) (a b : Point) :=
  ∃ f : ℝ → Point, Continuous f ∧ f 0 = a ∧ f 1 = b ∧ ∀ t, Unit t → P (f t)

variable {P Q : Point → Prop} {A B C : Point}

theorem Connect.weaken (h : Connect P A B) (sub : ∀ x, P x → Q x) :
    Connect Q A B := by
  obtain ⟨f,c,x,y,t⟩ := h
  exact ⟨f,c,x,y,fun v m => sub _ (t v m)⟩

theorem Connect.join (h : Connect P A B) (k : Connect P B C) : Connect P A C := by
  obtain ⟨f,c,x,y,t⟩ := h
  obtain ⟨g,d,u,v,w⟩ := k
  have cf : Continuous (fun z : ℝ => f (2*z)) :=
    c.comp (continuous_id.const_mul _)
  have cg : Continuous (fun z : ℝ => g (2*z-1)) :=
    d.comp ((continuous_id.const_mul _).sub continuous_const)
  refine ⟨fun z => if 2*z ≤ 1 then f (2*z) else g (2*z-1),
    cf.if_le cg (continuous_id.const_mul _) continuous_const ?_,?_,?_,?_⟩
  · intro z hz
    change 2*z = 1 at hz
    rw [hz,sub_self,y,u]
  · simpa using x
  · norm_num; exact v
  · rintro z ⟨a,b⟩
    dsimp only; split
    · exact t _ ⟨by linarith,by linarith⟩
    · exact w _ ⟨by linarith,by linarith⟩

def Low (x : Point) := Unit x.1 ∧ -1 ≤ x.2 ∧ x.2 ≤ 1

theorem opposite (pm : Miranda) (a b : Point) (h : Connect P (0,-1) (1,-1))
    (k : Connect Q a b) (sa : a.2 = -1) (sb : b.2 = 1)
    (hp : ∀ p, P p → Low p) (hq : ∀ p, Q p → Low p) :
    ∃ p, P p ∧ Q p := by
  obtain ⟨f,cf,f0,f1,pf⟩ := h
  obtain ⟨g,cg,g0,g1,qg⟩ := k
  let u := fun z : Point => (f z.1).1 - (g z.2).1
  let v := fun z : Point => (g z.2).2 - (f z.1).2
  have cu : Continuous u := (cf.comp continuous_fst).fst.sub (cg.comp continuous_snd).fst
  have cv : Continuous v := (cg.comp continuous_snd).snd.sub (cf.comp continuous_fst).snd
  have e (t) (m : Unit t) := hp _ (pf t m)
  have d (t) (m : Unit t) := hq _ (qg t m)
  obtain ⟨z,hz,hx,hy⟩ := pm u v cu cv
    (fun t m => by simpa [u,f0] using (d t m).1.1)
    (fun t m => by simpa [u,f1] using (d t m).1.2)
    (fun t m => by simpa [v,g0,sa] using (e t m).2.1)
    (fun t m => by simpa [v,g1,sb] using (e t m).2.2)
  have eq : f z.1 = g z.2 :=
    Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy).symm
  exact ⟨_,pf _ hz.1,eq.symm ▸ qg _ hz.2⟩

theorem slope (x y : ℝ) (h : Unit x) (g : Unit y) (t : ℝ) (u : Unit t) :
    Unit ((1-t)*x+t*y) ∧ ((1-t)*x+t*y ≤ max x y) ∧ min x y ≤ (1-t)*x+t*y := by
  have a := sub_nonneg.mpr u.2
  have b := u.1
  have c : (1-t)*x+t*y ≤ max x y := by
    linarith only [mul_le_mul_of_nonneg_left (le_max_left x y) a,
      mul_le_mul_of_nonneg_left (le_max_right x y) b]
  have d : min x y ≤ (1-t)*x+t*y := by
    linarith only [mul_le_mul_of_nonneg_left (min_le_left x y) a,
      mul_le_mul_of_nonneg_left (min_le_right x y) b]
  exact ⟨⟨(le_min h.1 g.1).trans d,c.trans (max_le h.2 g.2)⟩,c,d⟩

theorem ramp (x y : ℝ) (h : Unit x) (g : Unit y)
    (first : P (y,0))
    (rest : ∀ a b, Unit a → -1 ≤ b → b < 0 →
      min x y ≤ a → a ≤ max x y → P (a,b)) : Connect P (x,-1) (y,0) := by
  refine ⟨fun t => ((1-t)*x+t*y,t-1),?_,?_,?_,?_⟩
  · exact (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).prodMk (continuous_id.sub continuous_const)
  · simp
  · simp
  · intro t m
    by_cases e : t = 1
    · simpa [e] using first
    obtain ⟨u,v,w⟩ := slope x y h g t m
    exact rest _ _ u (by linarith [m.1]) (sub_neg.mpr (lt_of_le_of_ne m.2 e)) w v

theorem Connect.rev (h : Connect P A B) : Connect P B A := by
  obtain ⟨f,c,x,y,t⟩ := h
  refine ⟨fun z => f (1-z),c.comp (continuous_const.sub continuous_id),
    by simpa using y,by simpa using x,?_⟩
  intro z m
  exact t _ ⟨sub_nonneg.mpr m.2,by linarith [m.1]⟩

theorem alternating (pm : Miranda) {a b c z : ℝ}
    (ab : a < b) (bc : b < c)
    (p : Connect P (a,0) (c,0)) (q : Connect Q (b,0) (z,1))
    (hp : ∀ y, P y → Square y) (hq : ∀ y, Q y → Square y) :
    ∃ x, P x ∧ Q x := by
  have left {D : Point → Prop} {s t} (h : Connect D s t) : D s := by
    obtain ⟨f,_,e,_,m⟩ := h
    rw [← e]
    exact m 0 ⟨le_rfl,zero_le_one⟩
  have pa := left p
  have pc := left p.rev
  have qb := left q
  have ua : Unit a := (hp _ pa).1
  have uc : Unit c := (hp _ pc).1
  have ub : Unit b := (hq _ qb).1
  let X := fun y : Point => P y ∨ (Low y ∧ y.2 < 0 ∧ (y.1 ≤ a ∨ c ≤ y.1))
  let Y := fun y : Point => Q y ∨ (Low y ∧ y.2 < 0 ∧ y.1=b)
  have start : Connect X (0,-1) (a,0) :=
    ramp 0 a ⟨le_rfl,zero_le_one⟩ ua (.inl pa) (fun x y ux uy neg _ hi =>
      .inr ⟨⟨ux,uy,neg.le.trans zero_le_one⟩,neg,.inl (hi.trans (max_le ua.1 le_rfl))⟩)
  have last : Connect X (1,-1) (c,0) :=
    ramp 1 c ⟨zero_le_one,le_rfl⟩ uc (.inl pc) (fun x y ux uy neg lo _ =>
      .inr ⟨⟨ux,uy,neg.le.trans zero_le_one⟩,neg,.inr ((le_min uc.2 le_rfl).trans lo)⟩)
  have middle : Connect Y (b,-1) (b,0) :=
    ramp b b ub ub (.inl qb) (fun x y ux uy neg lo hi =>
      .inr ⟨⟨ux,uy,neg.le.trans zero_le_one⟩,neg,le_antisymm (by simpa using hi) (by simpa using lo)⟩)
  have xx := (start.join (p.weaken (fun _ h => .inl h))).join last.rev
  have yy := middle.join (q.weaken (fun _ h => .inl h))
  have inc (p : Point) (h : Square p) : Low p := ⟨h.1,by linarith [h.2.1],h.2.2⟩
  obtain ⟨v,px,qy⟩ := opposite pm _ _ xx yy rfl rfl
    (fun y h => h.elim (fun e => inc y (hp _ e)) And.left)
    (fun y h => h.elim (fun e => inc y (hq _ e)) And.left)
  rcases px with pv | ⟨_,neg,e⟩ <;> rcases qy with qv|⟨_,lt,d⟩
  · exact ⟨v,pv,qv⟩
  · exact (not_lt.mpr (hp _ pv).2.1 lt).elim
  · exact (not_lt.mpr (hq _ qv).2.1 neg).elim
  · rcases e with l|r <;> linarith

end Boundary.Disk

namespace Boundary.Disk
open KleinSwap BitScale
variable {V : Type} {G : V → V → Prop} {src : ℕ → V} {n : ℕ}

/-- It suffices to give a drawing in a rectangle. All source positions
are on the bottom edge and all sink positions are on the top edge.
Curves for vertex-disjoint edges (including isolated singletons as
constant curves) cannot intersect. Simplicity of each drawn edge is
unnecessary, so ordinary plane embeddings satisfy the drawing conditions. -/
structure Drawing (G : V → V → Prop) (src : ℕ → V) (n : ℕ) where
  loc : V → Point
  trace : V → V → Point → Prop
  bottom : ∀ i ≤ n, (loc (src i)).2 = 0
  ordered : ∀ i j, i < j → j ≤ n → (loc (src i)).1 < (loc (src j)).1
  top : ∀ v, (∀ y, ¬G v y) → (loc v).2 = 1
  inside : ∀ x y p, trace x y p → Square p
  node : ∀ v, trace v v (loc v)
  arc : ∀ x y, underlying G x y → Connect (trace x y) (loc x) (loc y)
  disjoint : ∀ x y a b p, trace x y p → trace a b p →
      x=a ∨ x=b ∨ y=a ∨ y=b

def support (d : Drawing G src n) (t : V) (p : Route V) (a : Point) :=
  ∃ x ∈ vertices t p, ∃ y ∈ vertices t p, d.trace x y a

theorem tracePath (d : Drawing G src n) {s t p} (h : Walk (underlying G) s t p) :
    Connect (support d t p) (d.loc s) (d.loc t) := by
  induction h with
  | nil s =>
    exact ⟨fun _ => d.loc s,continuous_const,rfl,rfl,
      fun _ _ => ⟨s,by simp [vertices],s,by simp [vertices],d.node s⟩⟩
  | @step s u t p e tail ih =>
    have hm : u ∈ vertices t p := by cases tail <;> simp [vertices]
    apply Connect.join (B:=d.loc u)
    · exact (d.arc s u e).weaken fun _ a =>
        ⟨s,List.mem_cons_self,u,List.mem_cons_of_mem _ hm,a⟩
    · apply ih.weaken
      rintro q ⟨x,a,y,b,g⟩
      exact ⟨x,List.mem_cons_of_mem _ a,y,List.mem_cons_of_mem _ b,g⟩

theorem boundary (pm : Miranda) (d : Drawing G src n) : Alternating G src n := by
  intro a b c ab bc cn z sink p q hp hq
  have left := tracePath d hp
  have right := tracePath d hq
  have srcEq (i) (hi : i ≤ n) : d.loc (src i) = ((d.loc (src i)).1,0) :=
    Prod.ext rfl (d.bottom i hi)
  rw [srcEq a (by omega),srcEq c cn] at left
  rw [srcEq b (by omega),show d.loc z = ((d.loc z).1,1) from Prod.ext rfl (d.top z sink)] at right
  have contained {t p x} (h : support d t p x) : Square x := by
    obtain ⟨i,_,j,_,h⟩ := h
    exact d.inside _ _ _ h
  obtain ⟨w,⟨x,px,y,py,s⟩,⟨r,qr,t,qt,u⟩⟩ := alternating pm
    (d.ordered a b ab (by omega)) (d.ordered b c bc cn)
    left right (fun _ => contained) (fun _ => contained)
  rcases d.disjoint _ _ _ _ _ s u with e|e|e|e
  · exact ⟨x,px,e.symm ▸ qr⟩
  · exact ⟨x,px,e.symm ▸ qt⟩
  · exact ⟨y,py,e.symm ▸ qr⟩
  · exact ⟨y,py,e.symm ▸ qt⟩

#print axioms alternating
#print axioms boundary
end Boundary.Disk
