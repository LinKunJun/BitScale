import Review
import AnalysisBounds

namespace BitScale.WidthThree
open KleinSwap (Unique Walk Edge Route cost)
inductive V (d : ℕ)
| A | B | S (i : Fin (d+1)) | T (i : Fin (d+1))
| X (i : Fin d) | Y (i : Fin d) | D (i : Fin d) | s (i : Fin d) | t (i : Fin d)
deriving DecidableEq
open V
variable {d : ℕ}

def number : V d → ℕ
| A => 0 | B => 1 | S i => 2+i | T i => 3+d+i
| V.X i => 4+2*d+i | V.Y i => 4+3*d+i | D i => 4+4*d+i
| s i => 4+5*d+i | t i => 4+6*d+i

theorem size : ∃ f : V d → Fin (7*d+4), Function.Injective f := by
  have lt (x : V d) : number x < 7*d+4 := by cases x <;> simp [number] <;> omega
  refine ⟨fun x => ⟨number x,lt x⟩,?_⟩
  intro x y e
  have h : number x = number y := congrArg Fin.val e
  cases x <;> cases y <;> simp [number] at * <;> omega

inductive G : V d → V d → Prop
| ba : G B A
| sa (i) : G (S i) A
| sb (i) : G (S i) B
| at' (i) : G A (T i)
| bt (i) : G B (T i)
| bx (i) : G B (V.X i)
| xa (i) : G (V.X i) A
| xy (i) : G (V.X i) (V.Y i)
| ay (i) : G A (V.Y i)
| dy (i) : G (D i) (V.Y i)
| db (i) : G (D i) B
| ua (i) : G (s i) A
| ud (i) : G (s i) (D i)
| vx (i) : G (t i) (V.X i)
| vd (i) : G (t i) (D i)

def level : V d → ℕ
| S _ | s _ | t _ => 0
| D _ => 1
| B => 2
| V.X _ => 3
| A => 4
| T _ | V.Y _ => 5

theorem top {x y : V d} (e : G x y) : level x < level y := by
  cases e <;> simp [level]

def Three (x y z u : V d) : Route (V d) := [(x,y),(y,z),(z,u)]

def Valid (w : Edge (V d) → ℤ) :=
  Unique G w B A [(B,A)] ∧
  Unique G w B (T 0) [(B,T 0)] ∧
  (∀ i : Fin (d+1), Unique G w (S i) (T i) (Two (S i) A (T i))) ∧
  ∀ i : Fin d,
    Unique G w (S i.castSucc) (V.Y i) (Three (S i.castSucc) B (V.X i) (V.Y i)) ∧
    Unique G w (s i) (V.Y i) (Two (s i) A (V.Y i)) ∧
    Unique G w (s i) (T i.succ) (Three (s i) (D i) B (T i.succ)) ∧
    Unique G w (t i) (V.Y i) (Two (t i) (D i) (V.Y i)) ∧
    Unique G w (t i) (T i.castSucc) (Three (t i) (V.X i) A (T i.castSucc))

def value (w : Edge (V d) → ℤ) (i : Fin (d+1)) := w (B,A) - (w (B,T i) - w (A,T i))

theorem start {w : Edge (V d) → ℤ} (win : Valid w) : 1 ≤ value w 0 := by
  have g := win.2.1.2 _ (.step .ba (.step (.at' 0) (.nil _))) (by simp)
  simp [cost] at g
  unfold value; omega

theorem step {w : Edge (V d) → ℤ} (win : Valid w) (i : Fin d) :
    2 * value w i.castSucc + 7 ≤ value w i.succ := by
  obtain ⟨c,e,f,g,h⟩ := win.2.2.2 i
  have p := win.1.2 _ (.step (.bx i) (.step (.xa i) (.nil _))) (by simp)
  have q := (win.2.2.1 i.castSucc).2 _ (.step (.sb _) (.step (.bt _) (.nil _))) (by simp [Two])
  have r := c.2 _ (.step (.sa _) (.step (.ay i) (.nil _))) (by simp [Three])
  have u := e.2 _ (.step (.ud i) (.step (.dy i) (.nil _))) (by simp [Two])
  have v := f.2 _ (.step (.ua i) (.step (.at' _) (.nil _))) (by simp [Three])
  have x := g.2 _ (.step (.vx i) (.step (.xy i) (.nil _))) (by simp [Two])
  have y := h.2 _ (.step (.vd i) (.step (.db i) (.step (.bt _) (.nil _)))) (by simp [Three])
  simp [cost,Two,Three] at p q r u v x y
  unfold value
  omega

theorem lower {w : Edge (V d) → ℤ} (win : Valid w)
    (peak : ℤ) (bound : ∀ x y, G x y → 1 ≤ w (x,y) ∧ w (x,y) ≤ peak) :
    8*(2:ℤ)^d - 7 ≤ 2*peak - 1 := by
  have h (i : ℕ) (hi : i ≤ d) : 8*(2:ℤ)^i - 7 ≤ value w ⟨i,by omega⟩ := by
    induction i with
    | zero => simpa using start win
    | succ i ih =>
      let j : Fin d := ⟨i,hi⟩
      have g : 8*(2:ℤ)^i - 7 ≤ value w j.castSucc := ih (by omega)
      change 8*(2:ℤ)^(i+1)-7 ≤ value w j.succ
      rw [pow_succ]
      linarith only [g,step win j]
  apply (h d le_rfl).trans
  let j : Fin (d+1) := ⟨d,by omega⟩
  change value w j ≤ _
  unfold value
  linarith only [(bound _ _ .ba).2,(bound _ _ (.at' j)).2,(bound _ _ (.bt j)).1]

#print axioms lower
end BitScale.WidthThree
