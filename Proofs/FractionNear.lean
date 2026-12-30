import FractionWalk
import SurvivePath
namespace BitScale.Fraction
open KleinSwap Finset
variable {V : Type} {G : V → V → Prop} {w : Edge V → ℤ}

-- A merged six-path sink supplies both baseline equalities.
theorem commonOrigin (r : Roots V) (u v t : V)
    (a : wins G w r.A u t) (b : wins G w r.A v t)
    (c : wins G w r.B u t) (e : wins G w r.B v t)
    (f : wins G w r.C u t) (g : wins G w r.C v t) :
    equalSink G w r.A r.B u v ∧ equalSink G w r.A r.C u v :=
  ⟨⟨t,a,b,c,e⟩,⟨t,a,b,f,g⟩⟩

def nearSync (G : V → V → Prop) (w : Edge V → ℤ) (r a : Roots V)
    (t : RowNodes V) (z b : V) :=
  equalSink G w r.A a.A t.o t.l ∧ equalSink G w r.C a.C t.o t.l ∧
  equalSink G w a.B a.C z t.o ∧ equalSink G w r.A a.A t.o t.r ∧
  equalSink G w r.C a.B t.o t.r ∧ (b = t.o ∨ equalSink G w a.A a.C b t.o)

theorem syncNear (d : Dist G w) {r a : Roots V} {t : RowNodes V} {z b : V}
    (h : nearSync G w r a t z b) :
    synced (asRow d r t) (asInterface d a t) (atV d a z) (atV d a b) := by
  obtain ⟨f,g,i,j,k,l⟩ := h
  refine ⟨d.force f,d.force g,d.force i,d.force j,d.force k,?_⟩
  rcases l with rfl|e
  · exact ⟨0,0,rfl,rfl⟩
  · exact d.force e

theorem throughPrefix {x u v t : V} {a p b : Route V}
    (ha : Walk G x u a) (hp : Walk G u v p) (hb : Walk G v t b)
    (h : Optimal G w x t (a++p++b)) : Optimal G w u v p := by
  refine ⟨hp,fun q hq => ?_⟩
  have comp := h.2 _ ((ha.join hq).join hb)
  simp only [cost_join] at comp
  omega

/-- Separate cell-group and chain terminals do not introduce a second
request for any original ordered pair. Rows and roles are carried by the
start/terminal type. Columns are recoverable from the identifying signal. -/
def cellKey (physical : ℕ → ℕ → ℕ) (x : ℕ × ℕ × Bool × ℕ) :=
  (x.1,x.2.2.1,x.2.2.2,
    if x.2.2.1 then physical x.1 x.2.1 else x.1 + physical x.1 x.2.1)

theorem endpointDistinct (physical : ℕ → ℕ → ℕ) (inj : ∀ i, Function.Injective (physical i)) :
    Function.Injective (cellKey physical) := by
  rintro ⟨i,j,b,k⟩ ⟨s,t,a,l⟩ h
  simp only [cellKey,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,e⟩ := h
  have z := inj i (a₁:=j) (a₂:=t) (by cases b <;> simp_all)
  rw [z]

def heavyRows (k : ℕ) (lost : ℕ → ℕ) := (range k).filter fun i => k < 48 * lost i

theorem heavyBound (k : ℕ) (pos : 0 < k) (lost : ℕ → ℕ)
    (budget : 48^2*(∑ i ∈ range k, lost i) ≤ k^2) :
    48 * (heavyRows k lost).card ≤ k := by
  let D := heavyRows k lost
  have h : ∑ _i ∈ D, k ≤ ∑ i ∈ D, 48 * lost i := by
    apply sum_le_sum
    intro i hi
    exact (mem_filter.mp hi).2.le
  rw [sum_const,smul_eq_mul,←mul_sum] at h
  have z := sum_le_sum_of_subset (f:=lost) (show D ⊆ range k from filter_subset _ _)
  apply Nat.le_of_mul_le_mul_right _ pos
  change 48 * D.card * k ≤ k*k
  linarith only [Nat.mul_le_mul_left 48 h,Nat.mul_le_mul_left (48^2) z,budget]

theorem nearFull (k : ℕ) (pk : 0 < k) {R C : ℕ → ℕ → Prop}
    (rows : Survive.Local k R) (cols : Survive.Local k C) (lost : ℕ → ℕ)
    (budget : 48^2*(∑ i ∈ range k, lost i) ≤ k^2)
    (D : ℕ → Finset ℕ) (miss : ∀ i < k, (D i).card ≤ lost i)
    (s : ℕ → Row) (a : ℕ → ℕ → Cell) (peak : ℤ)
    (rk : ∀ i < k, lost i < k → totalRow (s i) peak)
    (cl : ∀ i < k, lost i < k → ∀ j < k, j ∉ D i → completed (s i) (a i j))
    (inside : ∀ i < k, lost i < k → ∀ j l, j < k → l < k → j ∉ D i → l ∉ D i → C j l →
      cross (a i j).g (a i l).v (s i).z)
    (outside : ∀ i j, i < k → j < k → lost i < k → lost j < k → R i j → forward (s i) (s j)) :
    let t := (k+1)/2
    2^(t*(t-1)) + 1 ≤ peak := by
  let t := (k+1)/2
  let M := heavyRows k lost
  obtain ⟨x,y,r,len,_,p⟩ := Survive.survive rows pk (heavyBound k pk lost budget)
  have control (i : ℕ) (h : i < k ∧ i ∉ M) : lost i < k ∧ 48*(D i).card ≤ k := by
    have m : 48 * lost i ≤ k := le_of_not_gt (fun e => h.2 (mem_filter.mpr ⟨mem_range.mpr h.1,e⟩))
    have g := miss i h.1
    omega
  have strong (i : ℕ) (h : i < k ∧ i ∉ M) : 2^(t-1) * low (s i) ≤ high (s i) := by
    obtain ⟨l,few⟩ := control i h
    obtain ⟨u,v,n,sz,_,q⟩ := Survive.survive cols pk few
    have row := rk i h.1 l
    have b := (rowControl row).1
    have g := growCells q (fun j => input (a i j)) (low (s i)) (high (s i))
      (fun j hj => (cellControl (cl i h.1 l j hj.1 hj.2)).1)
      (fun j z hj hz e => crossingDouble row (cl i h.1 l _ hj.1 hj.2) (cl i h.1 l _ hz.1 hz.2)
        (inside i h.1 l j z hj.1 hz.1 hj.2 hz.2 e))
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (show t-1 ≤ n-1 by unfold t; omega)) (by omega)) g
  have g := grow p (fun i => low (s i)) (fun i => high (s i)) (t-1) strong
    (fun i j hi hj e => outerPass (outside i j hi.1 hj.1 (control i hi).1 (control j hj).1 e))
  have start := (rowControl (rk x p.first.1 (control x p.first).1)).1
  have last := (rowControl (rk y p.last.1 (control y p.last).1)).2.1
  have mult := mul_le_mul_of_nonneg_left start (show (0:ℤ) ≤ 2^(r*(t-1)) by positivity)
  have e := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2)
    (Nat.mul_le_mul_right (t-1) (show t ≤ r by unfold t;omega))
  change 2^(t*(t-1))+1 ≤ peak
  linarith only [e,g,start,last,mult]
#print axioms nearFull
end BitScale.Fraction

namespace BitScale.Fraction
open KleinSwap Finset
variable {V I : Type} [Fintype V] [Fintype I]
variable {G : V → V → Prop} {w : Edge V → ℤ}

def nearPass (G : V → V → Prop) (w : Edge V → ℤ) (a b : Roots V) (x y : RowNodes V) :=
  ∃ u z t, nearSync G w a u x z t ∧ nearSync G w b u y z t ∧ crossRequests G w u x.r y.l z

theorem nearForce (d : Dist G w) {a b : Roots V} {x y : RowNodes V}
    (h : nearPass G w a b x y) : forward (asRow d a x) (asRow d b y) := by
  obtain ⟨u,z,t,i,j,m⟩ := h
  exact ⟨asInterface d u x,asInterface d u y,atV d u z,atV d u t,
    syncNear d i,syncNear d j,forceCross d m⟩

theorem requestBudget (k : ℕ) (pk : 0 < k) (owner : I → ℕ) (col : I → ℕ)
    (row : ∀ i, owner i < k) (n : Fintype.card I ≤ 76*k^2)
    (lost : Finset I) (rate : 76*48^2*lost.card ≤ Fintype.card I) :
    ∃ (l : ℕ → ℕ) (D : ℕ → Finset ℕ),
       (48^2 * ∑ i ∈ range k, l i) ≤ k^2 ∧
       (∀ i, (D i).card ≤ l i) ∧
       (∀ i, l i < k → ∀ tag : Fin k → I, Function.Injective tag →
          (∀ j, owner (tag j) = i) → ∃ j, tag j ∉ lost) ∧
       (∀ i j, j ∉ D i → ∀ x, owner x = i → col x = j → x ∉ lost) := by
  classical
  let bad := fun i => lost.filter (fun x => owner x = i)
  let D := fun i => (bad i).image col
  refine ⟨fun i => (bad i).card,D,?_,fun i => card_image_le,?_,?_⟩
  · have h : lost.card = ∑ i ∈ range k, (bad i).card :=
      card_eq_sum_card_fiberwise (f:=owner) (s:=lost) (t:=range k)
        (fun x _ => mem_range.mpr (row x))
    rw [←h]
    linarith
  · intro i lt tag inj alloc
    by_contra! g
    have sub : univ.image tag ⊆ bad i := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨g j,alloc j⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at le
    exact (not_le.mpr lt) le
  · intro i j good x ow eq fail
    exact good (mem_image.mpr ⟨x,mem_filter.mpr ⟨fail,ow⟩,eq⟩)

def copies (k : ℕ) (owner : I → ℕ) (lost : Finset I) (i : ℕ) : Prop :=
  ∀ tag : Fin k → I, Function.Injective tag → (∀ j, owner (tag j) = i) → ∃ j, tag j ∉ lost
def completeLabels (owner col : I → ℕ) (lost : Finset I) (i j : ℕ) : Prop :=
  ∀ x, owner x = i → col x = j → x ∉ lost

theorem nearPeak (k : ℕ) (pk : 0 < k) {R C : ℕ → ℕ → Prop}
    (rows : Survive.Local k R) (cols : Survive.Local k C)
    (owner col : I → ℕ) (allocation : ∀ i, owner i < k)
    (n : Fintype.card I ≤ 76*k^2) (lost : Finset I)
    (rate : 76*48^2*lost.card ≤ Fintype.card I)
    (roots : ℕ → Roots V) (s : ℕ → RowNodes V) (a : ℕ → ℕ → ColNodes V)
    (rk : ∀ i < k, copies k owner lost i → rowRequests G w (roots i) (s i))
    (cl : ∀ i < k, copies k owner lost i → ∀ j < k, completeLabels owner col lost i j →
      cellRequests G w (roots i) (s i) (a i j))
    (inside : ∀ i < k, copies k owner lost i → ∀ j l, j < k → l < k →
      completeLabels owner col lost i j → completeLabels owner col lost i l → C j l →
      crossRequests G w (roots i) (a i j).g (a i l).v (s i).z)
    (outside : ∀ i j, i < k → j < k → copies k owner lost i → copies k owner lost j →
      R i j → nearPass G w (roots i) (roots j) (s i) (s j))
    (bits : ℕ) (fit : Fits G w bits) :
    let t := (k+1)/2
    t*(t-1) < bits := by
  have pos : ∀ i j, G i j → 0 < w (i,j) := fun i j h => (fit i j h).1
  have up : ∀ i j, G i j → w (i,j) ≤ 2^bits-1 := by intro i j h;have := (fit i j h).2;omega
  obtain ⟨d⟩ := hasDist pos
  obtain ⟨l,D,budget,miss,eligible,ok⟩ := requestBudget k pk owner col allocation n lost rate
  have h := nearFull k pk rows cols l budget D (fun i _ => miss i)
    (fun i => asRow d (roots i) (s i)) (fun i j => asCell d (roots i) (a i j)) (2^bits-1)
    (fun i hi lo => forceRow d pos up (rk i hi (eligible i lo)))
    (fun i hi lo j hj live => forceCell d (cl i hi (eligible i lo) j hj (ok i j live)))
    (fun i hi lo j l hj hl u v e => forceCross d
      (inside i hi (eligible i lo) j l hj hl (ok i j u) (ok i l v) e))
    (fun i j hi hj lu lv e => nearForce d (outside i j hi hj (eligible i lu) (eligible j lv) e))
  dsimp only at h ⊢
  by_contra! le
  have bound := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) le
  omega
#print axioms nearPeak
end BitScale.Fraction
