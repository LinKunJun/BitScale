import FractionLoss
namespace BitScale.Fraction

def origin (K : ℤ) : Entry := ⟨K,K,K⟩
def leftEnd (K L : ℤ) : Entry := ⟨K+1,K+1,K+1-L⟩
def rightEnd (K H : ℤ) : Entry := ⟨K,K,K-H⟩
def rightOuter (K H : ℤ) : Entry := ⟨K,K-H,K-H⟩
def row (K L H : ℤ) : Row :=
  ⟨origin K,leftEnd K L,rightEnd K H,origin (K/2)⟩
def interface (K L H : ℤ) : Interface :=
  ⟨origin K,leftEnd K L,rightOuter K H⟩
def cell (K x : ℤ) : Cell :=
  ⟨origin K,⟨K,K,K-x⟩,⟨K,K-x,K-x⟩,⟨K,K-x,K-2*x⟩,⟨K,K-2*x,K-2*x⟩⟩
def junction (K p q e : ℤ) : Entry := ⟨K+e,K+e-p,K+e-q⟩

theorem realizesTie {gu gv hu hv : ℤ} (h : gu - hu = gv - hv) :
    Tied gu gv hu hv := ⟨-gu,-gv,by omega,by omega⟩

theorem positiveTies (gu gv hu hv K : ℤ) (h : Tied gu gv hu hv)
    (a : gu < 3*K) (b : gv < 3*K) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ gu+u = gv+v ∧ hu+u = hv+v ∧ gu+u = 3*K := by
  have := tie h
  exact ⟨3*K-gu,3*K-gv,by omega,by omega,by omega,by omega,by omega⟩

theorem signalRow (K L H : ℤ) (p : 2 ≤ L) (m : L ≤ H) (big : 4*H < K) :
    totalRow (row K L H) (K+1) ∧ low (row K L H) = L ∧ high (row K L H) = H := by
  simp only [totalRow,low,high,row,origin,leftEnd,rightEnd,Y,Bounded]
  refine ⟨⟨⟨1,L-1,by omega,by omega,by omega,by omega⟩,realizesTie (by omega),?_,?_⟩,?_,?_⟩ <;> omega

theorem syncedRow (K L H : ℤ) :
    synced (row K L H) (interface K L H) (origin (K/2)) (origin K) := by
  simp only [synced,row,interface,origin,leftEnd,rightEnd,rightOuter]
  repeat' first | apply And.intro | apply realizesTie
  all_goals omega

theorem signalCell (K L H x : ℤ) (lo : L ≤ x) (hi : x ≤ H) :
    completed (row K L H) (cell K x) ∧ input (cell K x) = x := by
  simp only [completed,compare,Weak,input,Y,cell,row,origin,leftEnd,rightEnd]
  repeat' first | apply And.intro | apply realizesTie
  all_goals first | omega | (exact ⟨0,1,by omega,by omega⟩) | (exact ⟨0,0,by omega,by omega⟩)

theorem signalSinks (K L H x : ℤ) (lo : L ≤ x) (hi : x ≤ H)
    (p : 2 ≤ L) (big : 4*H < K) :
    ∃ u v r s : ℤ, 0 < u ∧ 0 < v ∧ 0 < r ∧ 0 < s ∧
      (leftEnd K L).C+u = 3*K ∧ (cell K x).v.C+v = 3*K ∧
      (leftEnd K L).A+u ≤ (cell K x).v.A+v ∧
      (rightEnd K H).A+r = 3*K ∧ (cell K x).v.A+s = 3*K ∧
      (rightEnd K H).C+r ≤ (cell K x).v.C+s := by
  refine ⟨2*K-1+L,2*K+x,2*K,2*K,?_⟩
  simp only [leftEnd,rightEnd,cell]
  omega

theorem signalInner (K u v : ℤ) (double : 2*u ≤ v) :
    cross (cell K u).g (cell K v).v (origin (K/2)) := by
  refine ⟨junction K (2*u) v 4,4,4,K+4-2*u-K/2,?_⟩
  simp [junction,cell,origin]
  omega

theorem signalOuter (K L H L' H' : ℤ) (ineq : H ≤ L') :
    forward (row K L H) (row K L' H') := by
  refine ⟨interface K L H,interface K L' H',origin (K/2),origin K,
    syncedRow _ _ _,syncedRow _ _ _,junction K H L' 4,4,3,K+4-H-K/2,?_⟩
  simp [junction,interface,origin,rightOuter,leftEnd]
  omega

def onG (x y : Entry) (p : ℤ) :=
  0 < p ∧ y.A = x.A+p ∧ y.B = x.B+p ∧ y.C ≤ x.C+p
def onV (x y : Entry) (p : ℤ) :=
  0 < p ∧ y.A = x.A+p ∧ y.B ≤ x.B+p ∧ y.C = x.C+p

theorem enterInner (K u v e : ℤ) (double : 2*u ≤ v) (p : 0 < u) (pe : 4 ≤ e) :
    onG (cell K u).g (junction K (2*u) v e) e ∧
    onV (cell K v).v (junction K (2*u) v e) e := by
  simp [onG,onV,cell,junction]
  omega

theorem enterOuter (K H L e : ℤ) (ineq : H ≤ L) (p : 0 < H) (pe : 4 ≤ e) :
    onG (rightOuter K H) (junction K H L e) e ∧
    onV (leftEnd K L) (junction K H L e) (e-1) := by
  simp [onG,onV,rightOuter,leftEnd,junction]
  omega

theorem passG (K p q q' e e' : ℤ) (mon : q ≤ q') (up : e < e') :
    onG (junction K p q e) (junction K p q' e') (e'-e) := by
  simp only [onG,junction]; omega

theorem passV (K p p' q e e' : ℤ) (mon : p ≤ p') (up : e < e') :
    onV (junction K p q e) (junction K p' q e') (e'-e) := by
  simp only [onV,junction]; omega

/-- Even when a competitor switches chains at any visited junction, every
component of the potential triple remains a valid lower bound. -/
theorem noSwitch {S : Type} (graph : S → S → Prop) (φ : S → Entry)
    (price : KleinSwap.Edge S → ℤ)
    (steps : ∀ i j, graph i j →
      onG (φ i) (φ j) (price (i,j)) ∨ onV (φ i) (φ j) (price (i,j)))
    {s t : S} {p} (w : KleinSwap.Walk graph s t p) :
    (φ t).A = (φ s).A + KleinSwap.cost price p ∧
      (φ t).B ≤ (φ s).B + KleinSwap.cost price p ∧
      (φ t).C ≤ (φ s).C + KleinSwap.cost price p := by
  induction w with
  | nil => simp [KleinSwap.cost]
  | @step x y t l edge tail ih =>
    have control := steps x y edge
    unfold onG onV at control
    change (φ t).A = (φ x).A + (price (x,y) + KleinSwap.cost price l) ∧
      (φ t).B ≤ (φ x).B + (price (x,y) + KleinSwap.cost price l) ∧
      (φ t).C ≤ (φ x).C + (price (x,y) + KleinSwap.cost price l)
    omega

def levelL (M i : ℕ) := (2:ℤ)^(i*M+1)
def levelH (M i : ℕ) := (2:ℤ)^((i+1)*M)
def levelX (M i j : ℕ) := (2:ℤ)^(i*M+j+1)
def scale (M : ℕ) := (2:ℤ)^(M^2+8)

theorem localBounds {M i j : ℕ} (hi : i < M) (hj : j < M) :
    2 ≤ levelL M i ∧ levelL M i ≤ levelX M i j ∧ levelX M i j ≤ levelH M i ∧
      4 * levelH M i < scale M := by
  have a : (i+1)*M ≤ M*M := Nat.mul_le_mul_right M hi
  have h : i*M+j+1 ≤ (i+1)*M := by rw [Nat.add_mul]; omega
  unfold levelL levelH levelX scale
  have t := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (show 1 ≤ i*M+1 by omega)
  rw [pow_one] at t
  refine ⟨t,pow_le_pow_right₀ (by norm_num) (by omega),
    pow_le_pow_right₀ (by norm_num) h,?_⟩
  rw [show (4:ℤ) = 2^2 by norm_num,←pow_add]
  apply pow_lt_pow_right₀ (by norm_num)
  rw [pow_two]
  omega

theorem crossRanks {M i j k : ℕ} (lt : j < k) :
    2 * levelX M i j ≤ levelX M i k := by
  unfold levelX
  rw [mul_comm,←pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem rowRanks {M i j : ℕ} (lt : i < j) :
    levelH M i ≤ levelL M j := by
  unfold levelH levelL
  exact pow_le_pow_right₀ (by norm_num)
    (Nat.le_trans (Nat.mul_le_mul_right M lt) (by omega))

#print axioms signalRow
#print axioms signalCell
#print axioms signalOuter
#print axioms noSwitch
#print axioms localBounds
end BitScale.Fraction
