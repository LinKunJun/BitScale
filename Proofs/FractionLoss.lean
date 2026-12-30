import Fraction
import Review
namespace BitScale.Fraction
open Finset
variable {A : Type} {G : A → A → Prop} {ok : A → Prop} {x y : A} {n : ℕ}

/-- Propagate an arbitrary multiplicative ratio along every surviving chain. -/
theorem grow (p : Chain G ok x y n) (lo hi : A → ℤ) (k : ℕ)
    (localGrowth : ∀ u, ok u → 2^k * lo u ≤ hi u)
    (link : ∀ u v, ok u → ok v → G u v → hi u ≤ lo v) :
    2^(n*k) * lo x ≤ hi y := by
  induction p with
  | point u a => simpa using localGrowth u a
  | @join a b c d m n left right adj ih jh =>
    have h := mul_le_mul_of_nonneg_left
      (ih.trans (link b c left.last right.first ‹G b c›)) (show (0:ℤ) ≤ 2^(n*k) by positivity)
    rw [Nat.add_mul,pow_add]
    linarith only [h,jh]

theorem growCells (p : Chain G ok x y n) (v : A → ℤ) (L H : ℤ)
    (lt : ∀ i, ok i → L ≤ v i ∧ v i ≤ H)
    (double : ∀ i j, ok i → ok j → G i j → 2*v i ≤ v j) :
    2^(n-1) * L ≤ H := by
  have g := grow p v (fun i => 2*v i) 1 (fun _ _ => by simp) double
  rw [Nat.mul_one] at g
  have e : n = n-1+1 := by have := p.pos; omega
  nth_rw 1 [e] at g
  rw [pow_succ] at g
  have start := mul_le_mul_of_nonneg_left (lt x p.first).1
    (show (0:ℤ) ≤ 2^(n-1) by positivity)
  linarith only [g,start,(lt y p.last).2]

/-- Local price conditions at the signals, including free fees at the two comparison sinks. -/
structure Row where
  o : Entry
  l : Entry
  r : Entry
  z : Entry

def low (s : Row) := Y s.l - Y s.o
def high (s : Row) := Y s.r - Y s.o

def totalRow (s : Row) (peak : ℤ) :=
  (∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ s.l.A = s.o.A + a ∧ s.o.C = s.l.C + b) ∧
  Tied s.z.B s.o.B s.z.C s.o.C ∧ Bounded peak s.r ∧ Bounded peak s.o

theorem rowControl {s : Row} {peak : ℤ} (ok : totalRow s peak) :
    2 ≤ low s ∧ high s ≤ 2*(peak-1) ∧ U s.z = U s.o := by
  obtain ⟨⟨a,b,pa,pb,ea,eb⟩,t,r,o⟩ := ok
  unfold low high Y
  unfold Bounded at r o
  exact ⟨by omega,by omega,tie t⟩

def compare (s t : Entry) :=
  ∃ a b : ℤ, s.A+a ≤ t.A+b ∧ t.C+b ≤ s.C+a

def completed (s : Row) (c : Cell) :=
  Weak c ∧ Tied c.o.A s.o.A c.o.B s.o.B ∧ Tied c.o.A s.o.A c.o.C s.o.C ∧
    compare s.l c.v ∧ compare c.v s.r

theorem cellControl {s : Row} {c : Cell} (h : completed s c) :
    (low s ≤ input c ∧ input c ≤ high s) ∧ X c.g = X s.o + 2*input c ∧ Y c.v = Y s.o + input c := by
  obtain ⟨core,x,y,⟨a,b,t,u⟩,⟨f,g,w,z⟩⟩ := h
  have h1 := (weakDouble core).2
  unfold X input Y at *
  unfold low high Y
  have eq := tie x
  have er := tie y
  omega

/-- Tight prefixes with a competing path from the third root. -/
def cross (g v z : Entry) :=
  ∃ (p : Entry) (a b d : ℤ), p.A = g.A + a ∧ p.B = g.B + a ∧
    p.A = v.A + b ∧ p.C = v.C + b ∧ p.B = z.B + d ∧ p.C ≤ z.C + d

theorem crossControl {g v z : Entry} (h : cross g v z) :
    U z ≤ Y v - X g := by
  obtain ⟨p,a,b,d,m,n,j,k,o,w⟩ := h
  unfold U Y X; omega

theorem crossingDouble {s : Row} {peak : ℤ} {a b : Cell}
    (r : totalRow s peak) (p : completed s a) (q : completed s b) (h : cross a.g b.v s.z) :
    2*input a ≤ input b := by
  have l := crossControl h
  rw [(rowControl r).2.2,(cellControl p).2.1,(cellControl q).2.2] at l
  unfold X Y U at l
  omega

structure Interface where
  o : Entry
  l : Entry
  r : Entry

def synced (s : Row) (t : Interface) (z b : Entry) :=
  Tied s.o.A s.l.A t.o.A t.l.A ∧ Tied s.o.C s.l.C t.o.C t.l.C ∧
  Tied z.B t.o.B z.C t.o.C ∧ Tied s.o.A s.r.A t.o.A t.r.A ∧
  Tied s.o.C s.r.C t.o.B t.r.B ∧ Tied b.A t.o.A b.C t.o.C

def forward (s t : Row) :=
  ∃ (a b : Interface) (z ref : Entry),
    synced s a z ref ∧ synced t b z ref ∧ cross a.r b.l z

theorem outerPass {s t : Row} (h : forward s t) : high s ≤ low t := by
  obtain ⟨a,b,z,ref,⟨_,_,f,m,n,p⟩,⟨r,q,_,_,_,e⟩,w⟩ := h
  have l := crossControl w
  unfold high low Y X U at *
  linarith only [l,tie f,tie m,tie n,tie p,tie r,tie q,tie e]

/- Robust boxes with d axes share an identical relative deletion budget. -/
variable {E B F : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Nonempty A] [Nonempty B] [Nonempty E] [Nonempty F]

def sparseRows (a d : ℕ) (D : A → Finset B) (M : Finset A) :=
  (4*32^d)^2 * (M.card * a + ∑ i, (D i).card) ≤ Fintype.card A * a

theorem rowBudget {d : ℕ} (D : A → Finset B) (M : Finset A)
    (size : sparseRows (Fintype.card B) d D M) :
    ∃ Z : Finset A, 4*32^d*Z.card ≤ Fintype.card A ∧
      ∀ i, i ∉ Z → i ∉ M ∧ 4*32^d*(D i).card ≤ Fintype.card B := by
  classical
  let v := 4*32^d
  let bad := univ.filter fun i => Fintype.card B < v*(D i).card
  have h := sum_le_sum (s:=bad) (f:=fun _ => Fintype.card B)
    (g:=fun i => v*(D i).card) (fun i hi => (mem_filter.mp hi).2.le)
  rw [sum_const,smul_eq_mul,←mul_sum] at h
  have b := h.trans (Nat.mul_le_mul_left v
    (sum_le_sum_of_subset (f:=fun i => (D i).card) (subset_univ bad)))
  have one : 1 ≤ v := by unfold v; exact Nat.mul_pos (by decide) (by positivity)
  have full : (M ∪ bad).card * Fintype.card B ≤ v * (M.card * Fintype.card B + ∑ i, (D i).card) := by
    have g := Nat.mul_le_mul_right (Fintype.card B) (card_union_le M bad)
    have a := Nat.mul_le_mul_right (M.card*Fintype.card B) one
    linarith
  refine ⟨M ∪ bad,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=B))
    change v^2 * _ ≤ _ at size
    change v * _ * _ ≤ _
    linarith only [Nat.mul_le_mul_left v full,size]
  · intro i hi
    simpa [bad,v] using hi

theorem twoLevel {d : ℕ} {R : Box A E} {C : Box B F} (SR : Strong R d) (SC : Strong C d)
    (D : A → Finset B) (M : Finset A)
    (size : sparseRows (Fintype.card B) d D M)
    (s : A → Row) (a : A → B → Cell) (peak : ℤ)
    (rk : ∀ i, i ∉ M → totalRow (s i) peak)
    (cl : ∀ i, i ∉ M → ∀ j, j ∉ D i → completed (s i) (a i j))
    (inside : ∀ i, i ∉ M → ∀ j k, j ∉ D i → k ∉ D i → C.adj j k →
      cross (a i j).g (a i k).v (s i).z)
    (outside : ∀ i j, i ∉ M → j ∉ M → R.adj i j → forward (s i) (s j))
    (b : ℕ) (exponent : b*(8^d)^2 ≤ Fintype.card A * (Fintype.card B - 8^d)) :
    2^b + 1 ≤ peak := by
  classical
  obtain ⟨Z,sz,good⟩ := rowBudget D M size
  obtain ⟨x,y,k,p,len⟩ := surviving SR Z sz
  let l := (Fintype.card B + 8^d - 1)/8^d
  have ceil (j : ℕ) : l ≤ j ↔ Fintype.card B ≤ 8^d*j := by
    have den : 0 < 8^d := by positivity
    unfold l; rw [Nat.div_le_iff_le_mul_add_pred den]; omega
  have long (i : A) (h : i ∉ Z) : 2^(l-1) * low (s i) ≤ high (s i) := by
    obtain ⟨hm,bd⟩ := good i h
    obtain ⟨u,v,t,q,nt⟩ := surviving SC (D i) bd
    have lower := (rowControl (rk i hm)).1
    have h1 := growCells q (fun j => input (a i j)) (low (s i)) (high (s i))
      (fun j hj => (cellControl (cl i hm j hj)).1)
      (fun j r hj hr o => crossingDouble (rk i hm) (cl i hm j hj) (cl i hm r hr) (inside i hm j r hj hr o))
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (Nat.sub_le_sub_right ((ceil t).mpr nt) 1)) (by omega)) h1
  have h2 := grow p (fun i => low (s i)) (fun i => high (s i)) (l-1) long
    (fun i j hi hj h => outerPass (outside i j (good i hi).1 (good j hj).1 h))
  have p8 : 0 < 8^d := by positivity
  have posB : 0 < Fintype.card B := Fintype.card_pos
  have full := (ceil l).mp le_rfl
  have lp : 1 ≤ l := by
    by_contra! fail
    have z : l = 0 := Nat.lt_one_iff.mp fail
    rw [z,mul_zero] at full;omega
  have ass : Fintype.card B - 8^d ≤ 8^d*(l-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have bigger : b ≤ k*(l-1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (8^d)^2 by positivity)
    linarith only [exponent,Nat.mul_le_mul len ass]
  have le := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) bigger
  have start := (rowControl (rk x (good x p.first).1)).1
  have last := (rowControl (rk y (good y p.last).1)).2.1
  have hh := mul_le_mul_of_nonneg_left start (show (0:ℤ) ≤ 2^(k*(l-1)) by positivity)
  linarith only [le,hh,h2,last]
#print axioms crossingDouble
#print axioms outerPass
#print axioms twoLevel
end BitScale.Fraction
