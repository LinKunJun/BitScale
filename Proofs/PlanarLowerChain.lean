import Review
import AnalysisBounds
import Undirected

namespace BitScale.Chain
open KleinSwap (Walk Unique Edge Route cost revPath walkRev revRev)
variable {d : ℕ}
inductive V (d : ℕ)
| a
| b (i : Fin (d+1))
| m (i : Fin d) (j : Bool)
deriving DecidableEq
open V
def num : V d → ℕ
| a => 0
| b i => 1+i.val
| m i false => 2+d+i.val
| m i true => 2+2*d+i.val

theorem size : ∃ f : V d → Fin (3*d+2), Function.Injective f := by
  have lt (x : V d) : num x < 3*d+2 := by
    cases x with
    | a => simp [num]
    | b i => simp [num]; omega
    | m i j => cases j <;> simp [num] <;> omega
  refine ⟨fun x => ⟨num x,lt x⟩,?_⟩
  intro x y h
  have e : num x = num y := congrArg Fin.val h
  rcases x with _|i|⟨i,_|_⟩ <;> rcases y with _|j|⟨j,_|_⟩ <;>
    simp [num] at * <;> omega

inductive G : V d → V d → Prop
| first : G (b 0) a
| first' : G a (b 0)
| back (i : Fin d) : G (b i.succ) (b i.castSucc)
| next (i : Fin d) : G (b i.castSucc) (b i.succ)
| ma (i j) : G (m i j) a
| am (i j) : G a (m i j)
| mb (i j) : G (m i j) (b i.succ)
| bm (i j) : G (b i.succ) (m i j)

theorem sym (x y : V d) (e : G x y) : G y x := by
  cases e <;> constructor

def go (i : Fin (d+1)) : Route (V d) :=
  Fin.induction (motive:=fun _ => Route (V d)) [(b 0,a)]
   (fun j p => (b j.succ,b j.castSucc)::p) i
theorem goZero : go (0:Fin (d+1)) = [(b 0,a)] := by simp only [go,Fin.induction_zero]
theorem goSucc (i : Fin d) : go i.succ = (b i.succ,b i.castSucc)::go i.castSucc := by
  simp only [go,Fin.induction_succ]

theorem goPath (i : Fin (d+1)) : Walk G (b i) a (go i) := by
  induction i using Fin.induction with
  | zero => rw [goZero];exact .step .first (.nil _)
  | succ i ih => rw [goSucc];exact .step (.back i) ih

def toPrev (i : Fin d) (j : Bool) : Route (V d) := (m i j,a) :: revPath (go i.castSucc)
def across (i : Fin d) := Two (m i false) (b i.succ) (m i true)

def Both (strict : Bool) (w : Edge (V d) → ℤ) (x y : V d) (p : Route (V d)) :=
  Meets strict G w x y p ∧ Meets strict G w y x (revPath p)
def Valid (strict : Bool) (w : Edge (V d) → ℤ) :=
  (∀ i : Fin (d+1), Both strict w (b i) a (go i)) ∧
  (∀ i : Fin d, ∀ j : Bool, Both strict w (m i j) (b i.castSucc) (toPrev i j)) ∧
  (∀ i : Fin d, Both strict w (m i false) (m i true) (across i))

def rt (w : Edge (V d) → ℤ) (x y : V d) := w (x,y)+w (y,x)
def total (w : Edge (V d) → ℤ) (i : Fin (d+1)) :=
  cost w (go i) + cost w (revPath (go i))
def debit (strict : Bool) : ℤ := if strict then 1 else 0

theorem pairGap {strict : Bool} {w : Edge (V d) → ℤ} {x y : V d} {p q}
    (h : Both strict w x y p) (walk : Walk G x y q) (ne : p ≠ q) :
    cost w p + cost w (revPath p) + 2*debit strict ≤ cost w q + cost w (revPath q) := by
  have r := walkRev sym walk
  rcases h with ⟨left,right⟩
  have diff : revPath p ≠ revPath q := by
    intro e
    have f := congrArg revPath e
    apply ne
    simpa [revRev] using f
  cases strict
  · change Optimal G w x y p at left
    change Optimal G w y x (revPath p) at right
    simp only [debit,Bool.false_eq_true,↓reduceIte]
    linarith only [left.2 q walk,right.2 _ r]
  · change Unique G w x y p at left
    change Unique G w y x (revPath p) at right
    simp only [debit,↓reduceIte]
    have l := left.2 q walk ne
    have g := right.2 _ r diff
    omega

theorem gain {strict : Bool} {w : Edge (V d) → ℤ} (win : Valid strict w) (i : Fin d) :
    total w i.castSucc + 3*debit strict ≤ rt w (b i.succ) (b i.castSucc) := by
  have h (j) : rt w (m i j) a + total w i.castSucc + 2*debit strict ≤
      rt w (m i j) (b i.succ) + rt w (b i.succ) (b i.castSucc) := by
    have cmp := pairGap (win.2.1 i j) (.step (.mb i j) (.step (.back i) (.nil _)))
      (by simp [toPrev])
    have r : revPath (toPrev i j) = go i.castSucc ++ [(a,m i j)] := by
      change revPath ((m i j,a)::revPath (go i.castSucc)) = _
      simp only [revPath,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
      rw [show ((go i.castSucc).reverse.map Prod.swap).reverse.map Prod.swap = go i.castSucc from revRev _]
      rfl
    rw [r,KleinSwap.cost_join] at cmp
    simp only [toPrev,cost,revPath,List.reverse_cons,List.reverse_nil,List.map_append,
      List.map_cons,List.map_nil,List.append_nil,List.cons_append,List.nil_append,List.sum_cons,
      List.sum_nil,Prod.swap_prod_mk] at cmp
    simp only [rt,total,cost,revPath]
    linarith only [cmp]
  have cross := pairGap (win.2.2 i) (.step (.ma i false) (.step (.am i true) (.nil _)))
    (by simp [across,Two])
  simp [cost,across,Two,revPath] at cross
  unfold rt at *
  linarith only [cross,h false,h true]
end BitScale.Chain
namespace BitScale.Chain
open KleinSwap (Walk Unique Edge Route cost revPath walkRev revRev)
open V
variable {d : ℕ}

theorem doubled {strict : Bool} {w : Edge (V d) → ℤ} (win : Valid strict w) (i : Fin d) :
    2*total w i.castSucc + 3*debit strict ≤ total w i.succ := by
  have g := gain win i
  have r : revPath (go i.succ) = revPath (go i.castSucc) ++ [(b i.castSucc,b i.succ)] := by
    simp [goSucc,revPath]
  unfold total
  rw [r,goSucc,KleinSwap.cost_join]
  simp only [total,cost,rt,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at *
  omega

theorem peak {strict : Bool} {w : Edge (V d) → ℤ} (win : Valid strict w)
    (B : ℤ) (bound : ∀ x y, G x y → 1 ≤ w (x,y) ∧ w (x,y) ≤ B) :
    (2:ℤ)^d ≤ 2*B := by
  have dp : 0 ≤ debit strict := by unfold debit;split <;> omega
  have growth (i : Fin (d+1)) : 2*(2:ℤ)^i.val ≤ total w i := by
    induction i using Fin.induction with
    | zero =>
      have p := (bound _ _ .first).1
      have q := (bound _ _ .first').1
      simp [total,goZero,cost,revPath];omega
    | succ i ih =>
      have g := doubled win i
      simp only [Fin.val_castSucc,Fin.val_succ,pow_succ] at *
      omega
  by_cases e : d = 0
  · rw [e,pow_zero]
    have := bound _ _ .first
    omega
  · let i : Fin d := ⟨d-1,by omega⟩
    have t : d = i.val+1 := by dsimp [i];omega
    have a := gain win i
    unfold rt at a
    have u := growth i.castSucc
    rw [Fin.val_castSucc] at u
    have v := (bound _ _ (.back i)).2
    have y := (bound _ _ (.next i)).2
    conv_lhs => rw [t,pow_succ]
    omega

def scale (i : ℕ) : ℤ := 4^i

def price : Edge (V d) → ℤ
| (a,b _) | (b _,a) => 1
| (b i,b j) => 3*scale (min i.val j.val)
| (m i _,a) | (a,m i _) => 3*scale i
| (m i _,b _) | (b _,m i _) => 2*scale i
| _ => 1

def height : V d → ℤ
| a => 0
| b i => scale i
| m i _ => 3*scale i

theorem sn (i : ℕ) : 0 < scale i := by unfold scale;positivity
theorem inc (i : ℕ) : scale (i+1) = 4*scale i := by unfold scale;rw [pow_succ,mul_comm]

theorem priceSym (x y : V d) : price (x,y) = price (y,x) := by
  cases x <;> cases y <;> simp [price,min_comm]

theorem pricePos (x y : V d) (e : G x y) : 0 < price (x,y) := by
  cases e <;> simp [price,min_def] <;>
    first | (rename_i i;linarith [sn i.val]) | (rename_i i j; linarith [sn i.val])

theorem descent (x y : V d) (e : G x y) : height x ≤ price (x,y) + height y := by
  have z : scale 0 = 1 := rfl
  cases e <;> simp [height,price,min_def,z,inc] <;>
    first | omega | (rename_i i;linarith [sn i.val]) | (rename_i i j; linarith [sn i.val])

theorem ascend (x y : V d) (e : G x y) : height y ≤ price (x,y) + height x := by
  rw [priceSym];exact descent _ _ (sym _ _ e)

theorem paid {x y : V d} {p} (h : Walk G x y p) :
    height x ≤ cost price p + height y ∧ height y ≤ cost price p + height x ∧
    0 ≤ cost price p ∧ (cost price p = 0 → p = []) := by
  induction h with
  | nil => simp [cost]
  | @step x y z p e _ ih =>
    have g : cost price ((x,y)::p) = price (x,y) + cost price p := by simp [cost]
    rw [g]
    obtain ⟨a,b,c,_⟩ := ih
    have r := descent _ _ e
    have s := ascend _ _ e
    have t := pricePos _ _ e
    refine ⟨by omega,by omega,by omega,fun _ => ?_⟩
    omega

theorem costBack (p : Route (V d)) : cost price (revPath p) = cost price p := by
  have e : price (d:=d) ∘ Prod.swap = price := by funext ⟨x,y⟩; exact priceSym y x
  simp [cost,revPath,List.map_map,e,List.map_reverse]

theorem reverseWin {x y : V d} {p} (w : Unique G price x y p) :
    Unique G price y x (revPath p) := by
  refine ⟨walkRev sym w.1,?_⟩
  intro q h ne
  have g := w.2 _ (walkRev sym h) (by intro e;apply ne;rw [e,revRev])
  rw [costBack] at g ⊢; exact g

theorem costGo (i : Fin (d+1)) : cost price (go i) = scale i := by
  induction i using Fin.induction with
  | zero => simp [goZero,cost,price,scale]
  | succ i ih =>
    rw [goSucc]
    simp [cost,price,min_def,inc] at *;omega

#print axioms peak
end BitScale.Chain
