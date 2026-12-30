import DyadicPath
namespace BitScale.Digits
open Finset

def high (L : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b+1, u => 2*L*high L b (u/L) + u%L

def low (L : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b+1, u => low L b (u/L) + (u%L)^2

def base (L b : ℕ) := 2*(b*L^2)+1
def offset (L b u : ℕ) := base L b * high L b u + low L b u

variable {L b u v w : ℕ}
theorem splitlt {m x y a c : ℕ} (h : x < y) (lt : a < m) :
    m*x+a < m*y+c := by
  have r := Nat.mul_le_mul_left m (show x+1 ≤ y from h)
  rw [Nat.mul_succ] at r
  omega

theorem spliteq {m x y a c : ℕ} (ha : a < m) (hc : c < m)
    (e : m*x+a = m*y+c) : x=y ∧ a=c := by
  rcases lt_trichotomy x y with h|rfl|h
  · exact ((splitlt (c:=c) h ha).ne e).elim
  · exact ⟨rfl,by omega⟩
  · exact ((splitlt (c:=a) h hc).ne e.symm).elim

theorem lowerDigits (hp : 0 < L) (h : u < L^(b+1)) : u/L < L^b :=
  (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [pow_succ] at h)

theorem highBound (hp : 0 < L) (b u : ℕ) : high L b u < (2*L)^b := by
  induction b generalizing u with
  | zero => simp [high]
  | succ b ih =>
    rw [high,pow_succ',← Nat.add_zero ((2*L)*(2*L)^b)]
    exact splitlt (ih _) (by have := Nat.mod_lt u hp; omega)

theorem lowBound (hp : 0 < L) (b u : ℕ) : low L b u ≤ b*L^2 := by
  induction b generalizing u with
  | zero => simp [low]
  | succ b ih =>
    rw [low,Nat.succ_mul]
    exact Nat.add_le_add (ih _) (Nat.pow_le_pow_left (Nat.mod_lt u hp).le 2)

theorem highMono (hp : 0 < L) (h : u < v) (hv : v < L^b) : high L b u < high L b v := by
  induction b generalizing u v with
  | zero => simp at hv;omega
  | succ b ih =>
    rw [high,high]
    rcases (Nat.div_le_div_right (c:=L) h.le).eq_or_lt with eq|lt
    · have e := Nat.div_add_mod u L
      rw [eq] at e ⊢
      have := Nat.div_add_mod v L
      omega
    · exact splitlt (ih lt (lowerDigits hp hv)) (by have := Nat.mod_lt u hp;omega)

theorem offsetMono (hp : 0 < L) (h : u < v) (hv : v < L^b) :
    offset L b u < offset L b v :=
  splitlt (highMono hp h hv) (by unfold base;have := lowBound hp b u;omega)

theorem offsetBound (hp : 0 < L) (b u : ℕ) : offset L b u < base L b * (2*L)^b := by
  have h := highBound hp b u
  have e : low L b u < base L b := by unfold base;have := lowBound hp b u;omega
  exact (splitlt (c:=0) h e).trans_eq (Nat.add_zero _)

theorem squares {x y z : ℕ} (h : x+y = 2*z) :
    2*z^2 ≤ x^2+y^2 ∧ (2*z^2 = x^2+y^2 → x=z ∧ y=z) := by
  have m : (x:ℤ) + y = 2*z := by exact_mod_cast h
  have q : (x:ℤ)^2+y^2 = 2*(z:ℤ)^2 + ((x:ℤ)-z)^2*2 := by
    rw [show (y:ℤ) = 2*z-x by omega]; ring
  constructor
  · have b : 2*(z:ℤ)^2 ≤ (x:ℤ)^2+y^2 := by linarith [sq_nonneg ((x:ℤ)-z)]
    exact_mod_cast b
  · intro e
    have b : 2*(z:ℤ)^2 = (x:ℤ)^2+y^2 := by exact_mod_cast e
    have z0 : (x:ℤ)-z = 0 := sq_eq_zero_iff.mp (by linarith)
    omega

/-- Equality of the packed high parts gives a coordinatewise midpoint.
The total squared norm is strictly convex unless every digit agrees. -/
theorem convex (hp : 0 < L) (hu : u < L^b) (hv : v < L^b) (hw : w < L^b)
    (e : high L b u + high L b v = 2*high L b w) :
    2*low L b w ≤ low L b u + low L b v ∧
    (2*low L b w = low L b u + low L b v → u = w ∧ v = w) := by
  induction b generalizing u v w with
  | zero => simp [low] at *;omega
  | succ b ih =>
    have ma := Nat.mod_lt u hp
    have mb := Nat.mod_lt v hp
    have mc := Nat.mod_lt w hp
    rw [high,high,high] at e
    have p : 2*L*(high L b (u/L)+high L b (v/L))+(u%L+v%L) =
        2*L*(2*high L b (w/L)) + 2*(w%L) := by linarith only [e]
    obtain ⟨ph,pl⟩ := spliteq (by omega) (by omega) p
    obtain ⟨l,t⟩ := ih (lowerDigits hp hu) (lowerDigits hp hv) (lowerDigits hp hw) ph
    obtain ⟨small,sharp⟩ := squares pl
    rw [low,low,low]
    constructor
    · omega
    · intro h
      obtain ⟨x,y⟩ := t (by omega)
      obtain ⟨a,c⟩ := sharp (by omega)
      have eu := Nat.div_add_mod u L
      have ev := Nat.div_add_mod v L
      rw [x] at eu
      rw [y] at ev
      have := Nat.div_add_mod w L
      omega

theorem noAP (hp : 0 < L) (hu : u < L^b) (hv : v < L^b) (hw : w < L^b)
    (mid : offset L b u + offset L b v = 2*offset L b w) : u = w ∧ v = w := by
  have lu := lowBound hp b u
  have lv := lowBound hp b v
  have lw := lowBound hp b w
  have e : base L b * (high L b u + high L b v) + (low L b u + low L b v) =
      base L b * (2*high L b w) + 2*low L b w := by unfold offset at mid; linarith only [mid]
  obtain ⟨a,c⟩ := spliteq (by unfold base;omega) (by unfold base;omega) e
  exact (convex hp hu hv hw a).2 c.symm

def Active (L b i j : ℕ) := ∃ u < L^b, j=i+offset L b u

theorem crossed {i j i' j' : ℕ} (hp : 0 < L) (a : Active L b i j) (c : Active L b i' j')
    (same : i+j = i'+j') (ne : (i,j) ≠ (i',j')) :
    ¬ Active L b i j' ∧ ¬ Active L b i' j := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := c
  constructor <;> rintro ⟨w,hw,h⟩ <;>
    obtain ⟨rfl,rfl⟩ := noAP hp hu hv hw (by omega) <;> simp_all

#print axioms crossed
end BitScale.Digits

namespace BitScale.Digits
open Finset
variable {L b u v w d : ℕ}

def highSteps (L : ℕ) : ℕ → ℕ → Finset ℤ
  | 0, _ => {0}
  | b+1, d =>
      (highSteps L b (d/L)).image (fun z => ((2*L:ℕ):ℤ)*z + (d%L:ℕ)) ∪
      (highSteps L b (d/L+1)).image (fun z => ((2*L:ℕ):ℤ)*z + ((d%L:ℕ):ℤ) - L)

theorem highStepsCount (L b d : ℕ) : (highSteps L b d).card ≤ 2^b := by
  induction b generalizing d with
  | zero => simp [highSteps]
  | succ b ih =>
    rw [highSteps,pow_succ]
    exact le_trans (card_union_le _ _) ((Nat.add_le_add (card_image_le.trans (ih _))
      (card_image_le.trans (ih _))).trans (by omega))

theorem carry (hp : 0 < L) (sum : u+d=v) :
    (u/L+d/L=v/L ∧ u%L+d%L=v%L) ∨
    (u/L+(d/L+1)=v/L ∧ u%L+d%L=v%L+L) := by
  have a := Nat.mod_lt u hp
  have b := Nat.mod_lt d hp
  have c := Nat.mod_lt v hp
  have e := Nat.div_add_mod u L
  have f := Nat.div_add_mod d L
  have g := Nat.div_add_mod v L
  by_cases lt : u%L+d%L < L
  · exact .inl (spliteq lt c (by rw [Nat.mul_add]; omega))
  · have h : u%L+d%L-L < L := by omega
    have q : L*(u/L+(d/L+1)) + (u%L+d%L-L) = L*(v/L)+v%L := by
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one];omega
    obtain ⟨l,r⟩ := spliteq h c q
    exact .inr ⟨l,by omega⟩

theorem highStepsMem (hp : 0 < L) (b : ℕ) (sum : u+d=v) :
    (high L b v : ℤ)-high L b u ∈ highSteps L b d := by
  induction b generalizing u v d with
  | zero => simp [highSteps,high]
  | succ b ih =>
    rw [highSteps,high,high]
    rcases carry hp sum with ⟨a,e⟩|⟨a,e⟩
    · apply mem_union.mpr
      refine .inl (mem_image.mpr ⟨_,ih a,?_⟩)
      simp only [Int.natCast_add,Int.natCast_mul]
      have m : ((u%L:ℕ):ℤ) + (d%L:ℕ) = (v%L:ℕ) := by exact_mod_cast e
      linarith only [m]
    · apply mem_union.mpr
      refine .inr (mem_image.mpr ⟨_,ih a,?_⟩)
      simp only [Int.natCast_add,Int.natCast_mul]
      have m : ((u%L:ℕ):ℤ) + (d%L:ℕ) = ((v%L:ℕ):ℤ)+L := by exact_mod_cast e
      linarith only [m]

def singleSteps (L b d : ℕ) : Finset ℤ :=
  (highSteps L b d ×ˢ range (base L b)).image
    (fun p => (base L b:ℤ)*p.1 + p.2 - ((b*L^2:ℕ):ℤ))

theorem singleCount (L b d : ℕ) :
    (singleSteps L b d).card ≤ 2^b*base L b := by
  unfold singleSteps
  apply card_image_le.trans
  rw [card_product,card_range]
  exact Nat.mul_le_mul_right _ (highStepsCount L b d)

theorem singleMem (hp : 0 < L) (b : ℕ) (sum : u+d=v) :
    (offset L b v:ℤ) - offset L b u ∈ singleSteps L b d := by
  have hu := lowBound hp b u
  have hv := lowBound hp b v
  let a := b*L^2 + low L b v - low L b u
  have h : a < base L b := by unfold a base;omega
  refine mem_image.mpr ⟨(_,a),mem_product.mpr ⟨highStepsMem hp b sum,mem_range.mpr h⟩,?_⟩
  dsimp only [offset]
  rw [mul_sub,Int.natCast_add,Int.natCast_add,Int.natCast_mul (base L b),Int.natCast_mul (base L b)]
  unfold a
  omega

def steps (L b : ℕ) (D : Finset ℕ) : Finset ℤ := D.biUnion (singleSteps L b)

theorem stepsCount (L b : ℕ) (D : Finset ℕ) :
    (steps L b D).card ≤ D.card*(2^b*base L b) := by
  unfold steps
  apply card_biUnion_le.trans
  have t := sum_le_sum (s:=D) fun d _ => singleCount L b d
  simpa only [sum_const,smul_eq_mul] using t

theorem stepsMem {D : Finset ℕ} (hp : 0 < L) (b : ℕ) (le : u ≤ v) (h : v-u ∈ D) :
    (offset L b v:ℤ)-offset L b u ∈ steps L b D :=
  mem_biUnion.mpr ⟨_,h,singleMem hp b (by omega)⟩

def crossings (L b : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) :=
  (range (L^b) ×ˢ range (L^b) ×ˢ range (L^b)).filter
    (fun p => p.2.1 < p.2.2 ∧ p.2.2 - p.2.1 ∈ D) |>.image
    (fun p => (p.1+offset L b p.2.1,p.1+offset L b p.2.2))

theorem crossingsCount (L b : ℕ) (hp : 0 < L) (D : Finset ℕ) :
    (crossings L b D).card ≤ (L^b + base L b*(2*L)^b)*(D.card*(2^b*base L b)) := by
  let S := range (L^b + base L b*(2*L)^b) ×ˢ steps L b D
  let f := fun p : ℕ × ℤ => (p.1, ((p.1 : ℤ)+p.2).toNat)
  have sub : crossings L b D ⊆ S.image f := by
    intro p m
    obtain ⟨⟨i,u,v⟩,mem,rfl⟩ := mem_image.mp m
    obtain ⟨h,a,c⟩ := mem_filter.mp mem
    have il : i < L^b := mem_range.mp (mem_product.mp h).1
    have bnd := offsetBound hp b u
    refine mem_image.mpr ⟨(i+offset L b u,_),mem_product.mpr ⟨mem_range.mpr (by omega),
      stepsMem hp b (u:=u) (v:=v) a.le c⟩,?_⟩
    dsimp [f]
    congr 1
    omega
  apply (card_le_card sub).trans
  apply card_image_le.trans
  unfold S
  rw [card_product,card_range]
  exact Nat.mul_le_mul_left _ (stepsCount _ _ _)
#print axioms stepsCount
#print axioms stepsMem
#print axioms crossingsCount
end BitScale.Digits

namespace BitScale.Digits
open Finset Survive

theorem baseEstimate (b : ℕ) : base (2^b) b ≤ 2^(3*b+2) := by
  have h := Nat.mul_le_mul_right ((2^b)^2) (Nat.lt_two_pow_self (n:=b)).le
  have p : 1 ≤ (2^b)^3 := by exact Nat.one_le_two_pow.trans (by
    exact Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _)
  unfold base
  rw [pow_add,Nat.mul_comm 3 b,pow_mul]
  nlinarith only [h,p]

theorem lengthEstimate (b : ℕ) :
    (2^b)^b + base (2^b) b * (2*2^b)^b ≤ (2^b)^b * 2^(4*b+3) := by
  have t := Nat.mul_le_mul_right ((2*2^b)^b) (baseEstimate b)
  apply le_trans (Nat.add_le_add_left t _)
  rw [Nat.mul_pow]
  have eq : 2^(3*b+2)*(2^b*(2^b)^b) = (2^b)^b * 2^(4*b+2) := by
    rw [show 4*b+2 = 3*b+2 + b by omega,pow_add 2 (3*b+2) b]
    ring
  rw [eq,show 4*b+3 = 4*b+2+1 by omega,pow_succ 2 (4*b+2),←mul_assoc]
  have h := Nat.mul_le_mul_left ((2^b)^b) (Nat.one_le_two_pow (n:=4*b+2))
  omega

theorem logEstimate (b : ℕ) :
    (((2^b)^b).log2+2)^2 ≤ 2^(4*b+4) := by
  rw [←pow_mul,Nat.log2_two_pow,show 4*b+4 = (2*b+2)*2 by omega,pow_mul]
  apply Nat.pow_le_pow_left _ 2
  rw [pow_add,Nat.mul_comm 2 b,pow_mul]
  have lb : (b:ℕ) ≤ 2^b := Nat.lt_two_pow_self.le
  have sq := Nat.pow_le_pow_left lb 2
  have pos : 0 < (2^b)^2 := by positivity
  rw [pow_two b] at sq
  omega

theorem stepEstimate {b C : ℕ} {D : Finset ℕ}
    (h : D.card ≤ C * (((2^b)^b).log2+2)^2) :
    D.card * (2^b * base (2^b) b) ≤ C*2^(8*b+6) := by
  have lo := h.trans (Nat.mul_le_mul_left C (logEstimate b))
  have hi := Nat.mul_le_mul_left (2^b) (baseEstimate b)
  apply (Nat.mul_le_mul lo hi).trans_eq
  rw [show 8*b+6 = (4*b+4)+(b+(3*b+2)) by omega,pow_add 2 (4*b+4),pow_add 2 b (3*b+2)]
  ring

theorem crossingEstimate {b C : ℕ} {D : Finset ℕ}
    (h : D.card ≤ C * (((2^b)^b).log2+2)^2) :
    (crossings (2^b) b D).card ≤ (2^b)^b * C*2^(12*b+9) := by
  apply (crossingsCount _ _ (by positivity) _).trans
  apply (Nat.mul_le_mul (lengthEstimate b) (stepEstimate h)).trans_eq
  rw [show 12*b+9 = 4*b+3+(8*b+6) by omega,pow_add 2 (4*b+3)]
  ring

theorem physical (ar : Cayley) :
    ∃ C : ℕ, ∀ b : ℕ, let L := 2^b; let k := L^b
      ∃ D : Finset ℕ,
      (∀ u v, u < v → v < k → offset L b u < offset L b v) ∧
      (∀ i < k, ∀ u < k, i+offset L b u < k*2^(4*b+3)) ∧
      (∀ u < k, ∀ v < k, ∀ w < k,
        offset L b u + offset L b v = 2*offset L b w → u = w ∧ v = w) ∧
      (∀ i j i' j', Active L b i j → Active L b i' j' → i+j = i'+j' →
        (i,j) ≠ (i',j') → ¬Active L b i j' ∧ ¬Active L b i' j) ∧
      (steps L b D).card ≤ C*2^(8*b+6) ∧
      (crossings L b D).card ≤ k*C*2^(12*b+9) ∧
      (∀ i < k, ∀ u < k, ∀ v < k, u < v → v-u ∈ D →
        (i+offset L b u, i+offset L b v) ∈ crossings L b D) ∧
      (∀ S : Finset ℕ, 48*S.card ≤ k →
        ∃ l : List ℕ, l.Nodup ∧ (∀ a ∈ l, a < k ∧ a ∉ S) ∧
          l.IsChain (fun x y => x < y ∧ y-x ∈ D) ∧ k ≤ 2*l.length) := by
  obtain ⟨C,paths⟩ := lemmaD1 ar
  refine ⟨C,fun b => ?_⟩
  dsimp only
  obtain ⟨D,h,_,good⟩ := paths ((2^b)^b) (by positivity)
  have hp : 0 < 2^b := by positivity
  refine ⟨D,fun _ _ a v => offsetMono hp a v,?_,fun _ a _ u _ v => noAP hp a u v,
    fun _ _ _ _ => crossed hp,(stepsCount _ _ _).trans (stepEstimate h),crossingEstimate h,?_,?_⟩
  · intro i hi u _
    exact (Nat.add_lt_add hi (offsetBound hp b u)).trans_le (lengthEstimate b)
  · intro i hi u hu v hv lt d
    exact mem_image.mpr ⟨(i,u,v),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,
      mem_product.mpr ⟨mem_range.mpr hu,mem_range.mpr hv⟩⟩,lt,d⟩,rfl⟩
  · intro S e
    obtain ⟨l,p,q,t,c,_⟩ := good S e
    exact ⟨l,p,q,t,c⟩
#print axioms physical
end BitScale.Digits
