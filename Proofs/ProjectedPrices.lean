import ProjectedLayers
import FractionLoss
namespace BitScale.Projected.Prices
open BitScale BitScale.Fraction
variable {K M i j : ℕ}

def amount (M i j : ℕ) : ℤ := 2^(i*M+j+1)
def base (M i : ℕ) : ℤ := 2^(i*M+1)
def peak (M i : ℕ) : ℤ := 2^((i+1)*M)
def scale (M : ℕ) : ℤ := 2^(M^2+8)

theorem levels (hi : i<M) (hj : j<M) :
    2 ≤ base M i ∧ base M i ≤ amount M i j ∧ amount M i j ≤ peak M i ∧
    4*peak M i < scale M ∧ scale M = 2 * 2^(M^2+7) := by
  have le (m n : ℕ) (h : m ≤ n) : (2:ℤ)^m ≤ 2^n := pow_le_pow_right₀ (by norm_num) h
  have p : 2 ≤ base M i := le 1 _ (by omega)
  have q : base M i ≤ amount M i j := le _ _ (by omega)
  have r : amount M i j ≤ peak M i := le _ _ (by rw [Nat.succ_mul]; omega)
  have bound : (i+1)*M ≤ M^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hi
  have last : peak M i ≤ 2^(M^2) := le _ _ bound
  have id : scale M = 256*2^(M^2) := by unfold scale; rw [pow_add];ring
  refine ⟨p,q,r,by omega,?_⟩
  unfold scale
  rw [show M^2+8=M^2+7+1 by omega,pow_succ,mul_comm]

theorem innerOrder (M i u v : ℕ) (e : u<v) :
    2*amount M i u ≤ amount M i v := by
  unfold amount
  rw [mul_comm,←pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem outerOrder (M u v : ℕ) (e : u<v) : peak M u ≤ base M v := by
  unfold peak base
  exact pow_le_pow_right₀ (by norm_num)
    ((Nat.mul_le_mul_right M e).trans (Nat.le_succ _))

def row (K L H : ℤ) : Fraction.Row :=
  ⟨BitScale.entry K 0 0,BitScale.entry (K+1) 0 L,BitScale.entry K 0 H,BitScale.entry (K/2) 0 0⟩
def cell (K x : ℤ) : Cell :=
  ⟨BitScale.entry K 0 0,BitScale.entry K 0 x,BitScale.entry K x x,BitScale.entry K x (2*x),
    BitScale.entry K (2*x) (2*x)⟩
def outer (K L H : ℤ) : Interface :=
  ⟨BitScale.entry K 0 0,BitScale.entry (K+1) 0 L,BitScale.entry K H H⟩

theorem tied {gu gv hu hv : ℤ} (eq : gu-hu=gv-hv) :
    Tied gu gv hu hv := ⟨-gu,-gv,by omega,by omega⟩

theorem positiveFees (K gu gv hu hv : ℤ) (p : 1 < K) (ug : gu ≤ K+1)
    (vg : gv ≤ K+1) (same : gu-hu=gv-hv) :
    0 < 3*K-gu ∧ 0 < 3*K-gv ∧ gu + (3*K-gu) = gv + (3*K-gv) ∧
      hu + (3*K-gu) = hv + (3*K-gv) := by omega

theorem rowPrices (K L H : ℤ) (k : 2 ≤ L) (l : L ≤ H) (h : 4*H < K) :
    totalRow (row K L H) (K+1) ∧
    synced (row K L H) (outer K L H) (BitScale.entry (K/2) 0 0) (BitScale.entry K 0 0) := by
  constructor
  · refine ⟨⟨1,L-1,le_rfl,by omega,?_,?_⟩,tied ?_,?_,?_⟩ <;>
      simp only [row,BitScale.entry,Bounded] <;> omega
  · unfold synced
    repeat' first | apply And.intro | apply tied
    all_goals simp only [row,outer,BitScale.entry] <;> omega

theorem cellPrices (K L H x : ℤ) (a : 2 ≤ L) (b : L ≤ x) (c : x ≤ H) (d : 4*H+1 < K) :
    completed (row K L H) (cell K x) ∧ 0 < K/2 - 2*x ∧ 0 < K/2-H ∧
      input (cell K x) = x ∧ low (row K L H) = L ∧ high (row K L H) = H := by
  refine ⟨⟨?_,tied ?_,tied ?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · unfold Weak
    repeat' first | apply And.intro | apply tied
    all_goals simp only [cell,BitScale.entry] <;> omega
  · simp only [cell,row,BitScale.entry] <;> omega
  · simp only [cell,row,BitScale.entry] <;> omega
  · exact ⟨3*K-(K+1-L),3*K-(K-x),by simp only [cell,row,BitScale.entry] <;> omega,
      by simp only [cell,row,BitScale.entry] <;> omega⟩
  · exact ⟨3*K-K,3*K-K,by simp only [cell,row,BitScale.entry] <;> omega,
      by simp only [cell,row,BitScale.entry] <;> omega⟩
  all_goals try omega
  all_goals simp only [cell,row,BitScale.entry,low,high,input,Y] <;> omega

theorem crossPrices (K u v e δ : ℤ) (h : u ≤ v) :
    Fraction.cross (BitScale.entry K u u) (BitScale.entry (K+δ) 0 v) (BitScale.entry (K/2) 0 0) := by
  refine ⟨BitScale.entry (K+e) u v,e,e-δ,K+e-u-K/2,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [BitScale.entry] <;> omega

theorem localPrices (hi : i<M) (hj : j<M) :
    totalRow (row (scale M) (base M i) (peak M i)) (scale M+1) ∧
    completed (row (scale M) (base M i) (peak M i)) (cell (scale M) (amount M i j)) ∧
    synced (row (scale M) (base M i) (peak M i)) (outer (scale M) (base M i) (peak M i))
       (BitScale.entry (scale M/2) 0 0) (BitScale.entry (scale M) 0 0) ∧
    0 < scale M/2 - 2*amount M i j ∧ 0 < scale M/2-peak M i := by
  obtain ⟨a,b,c,d,e⟩ := levels hi hj
  obtain ⟨r,s⟩ := rowPrices _ _ _ a (b.trans c) d
  obtain ⟨f,g,h,_⟩ := cellPrices (scale M) _ _ _ a b c (by omega)
  exact ⟨r,f,s,g,h⟩
#print axioms localPrices
#print axioms crossPrices
end BitScale.Projected.Prices
