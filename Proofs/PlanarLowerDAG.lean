import PlanarLower

namespace BitScale.WidthThree
open KleinSwap (Unique Walk Edge Route cost)
open V
variable {d : ℕ}

def z (i : ℕ) : ℤ := 8*2^i-7
def U (d : ℕ) := z d + 5
def L (d i : ℕ) := U d - z i

def price : Edge (V d) → ℤ
| (B,A) => U d
| (S i,A) => U d + L d i - 1
| (S _,B) => U d
| (A,T _) => U d
| (B,T i) => U d + L d i
| (B,V.X _) => U d - 1
| (V.X _,A) => 2
| (V.X _,V.Y _) => 2
| (A,V.Y i) => z i + 3
| (D i,V.Y _) => L d i - 1
| (D _,B) => 1
| (s i,A) => U d + (L d i - 1) - (z i + 3) - 1
| (s _,D _) => U d
| (t i,V.X _) => U d + (L d i - 1) - 2 + 1
| (t _,D _) => U d
| _ => 1

theorem zpos (i : ℕ) : 1 ≤ z i := by
  have e : (0:ℤ) < 2^i := by positivity
  unfold z;omega
theorem zstep (i : ℕ) : z (i+1) = 2*z i + 7 := by unfold z;rw [pow_succ];ring
theorem up (d : ℕ) : 6 ≤ U d := by unfold U;have := zpos d;omega
theorem rangeL {i : ℕ} (h : i ≤ d) : 5 ≤ L d i ∧ L d i < U d := by
  have a : z i ≤ z d := by
    unfold z; linarith only [pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) h]
  unfold L U;have := zpos i;omega

theorem positive (x y : V d) (e : G x y) : 0 < price (x,y) := by
  have u := up d
  cases e <;> simp only [price] <;>
    first | omega | (rename_i i; have := zpos i.val; have a := rangeL (d:=d) (i:=i.val) (by omega);unfold L at *;omega)

def toT (j : Fin (d+1)) : V d → ℤ
| A => U d
| B => U d + L d j
| V.X _ => U d + 2
| D _ => 1 + U d + L d j
| T i => if i = j then 0 else 10*U d
| V.Y _ => 10*U d
| _ => 0

def toY (j : Fin d) : V d → ℤ
| A => z j + 3
| B => U d + 1
| V.X i => if i = j then 2 else 2 + (z j + 3)
| D i => if i = j then L d j - 1 else 0
| T _ => 10*U d
| V.Y i => if i = j then 0 else 10*U d
| _ => 0

def toA : V d → ℤ
| B => U d
| V.X _ => 2
| T _ | V.Y _ => 10*U d
| _ => 0

def Potential (p : V d → ℤ) := ∀ x y, G x y → p x ≤ price (x,y) + p y

theorem admissT (j : Fin (d+1)) : Potential (toT j) := by
  intro x y e
  have a := up d
  have b := rangeL (d:=d) (i:=j.val) (by omega)
  have m := positive x y e
  cases e <;> simp only [price,toT] at * <;> (try split) <;>
    first | omega | (subst_vars;omega)

theorem admissY (j : Fin d) : Potential (toY j) := by
  intro x y e
  have a := up d
  have b := rangeL (d:=d) (i:=j.val) (by omega)
  have z1 := zpos j
  have m := positive x y e
  cases e <;> simp only [price,toY] at * <;> (try split) <;>
    first | omega | (subst_vars;unfold L at *;omega)

theorem admissA : Potential (toA (d:=d)) := by
  intro x y e
  have a := up d
  have m := positive x y e
  cases e <;> simp only [price,toA] at * <;> omega

theorem estimate {x y : V d} {r : Route (V d)} (p : V d → ℤ)
    (hp : Potential p) (h : Walk G x y r) : p x ≤ cost price r + p y := by
  induction h with
  | nil => simp [cost]
  | @step x y z l e _ ih =>
    change _ ≤ price (x,y) + cost price l + p z
    linarith only [hp x y e,ih]

theorem trivialPath (x : V d) : Unique G price x x [] := by
  have path {s t : V d} {p} (h : Walk G s t p) : level s ≤ level t := by
    induction h with
    | nil => exact le_rfl
    | step e _ ih => exact (top e).le.trans ih
  refine ⟨.nil _,?_⟩
  intro q walk ne
  cases walk with
  | nil => exact (ne rfl).elim
  | step e tail => exact ((not_lt.mpr (path tail)) (top e)).elim

theorem extend {x y r : V d} {p} {f : V d → ℤ}
    (hf : Potential f) (target : f r = 0) (e : G x y)
    (ok : Unique G price y r p)
    (first : ∀ z, G x z → y ≠ z → price (x,y) + cost price p < price (x,z) + f z) :
    Unique G price x r ((x,y)::p) := by
  have xr : x ≠ r := by
    have path {s t : V d} {l} (h : Walk G s t l) : level s ≤ level t := by
      induction h with
      | nil => exact le_rfl
      | step a _ ih => exact (top a).le.trans ih
    exact fun eq => (ne_of_lt ((top e).trans_le (path ok.1))) (congrArg level eq)
  refine ⟨.step e ok.1,?_⟩
  intro q walk ne
  cases walk with
  | nil => contradiction
  | @step _ z _ l a tail =>
    change price (x,y) + cost price p < price (x,z) + cost price l
    by_cases same : y = z
    · subst z
      exact add_lt_add_right (ok.2 _ tail (fun h => ne (by rw [h]))) _
    · linarith only [first z a same,estimate _ hf tail,target]
end BitScale.WidthThree
namespace BitScale.WidthThree
open KleinSwap (Unique Walk Edge Route cost)
open V
variable {d : ℕ}

theorem pathA : Unique G (price (d:=d)) B A [(B,A)] := by
  apply extend admissA rfl .ba (trivialPath _)
  intro y e ne
  have h := up d
  cases e <;> simp [price,toA,cost] at *
  all_goals first | omega | (rename_i i;have r := rangeL (d:=d) (i:=i.val) (by omega);omega)

theorem pathAT (j : Fin (d+1)) : Unique G price A (T j) [(A,T j)] := by
  apply extend (admissT j) (by simp [toT]) (.at' _) (trivialPath _)
  intro y e ne
  have h := up d
  cases e <;> simp [price,toT,cost] at *
  all_goals first | (split;contradiction;omega) | (rename_i i;have r := zpos i.val;omega)

theorem pathBT (j : Fin (d+1)) : Unique G price B (T j) [(B,T j)] := by
  apply extend (admissT j) (by simp [toT]) (.bt _) (trivialPath _)
  intro y e ne
  have h := up d
  have l := rangeL (d:=d) (i:=j.val) (by omega)
  cases e <;> simp [price,toT,cost] at *
  all_goals first | omega | (rename_i i;have r := rangeL (d:=d) (i:=i.val) (by omega);split <;> omega)

theorem pathAY (j : Fin d) : Unique G price A (V.Y j) [(A,V.Y j)] := by
  apply extend (admissY j) (by simp [toY]) (.ay _) (trivialPath _)
  intro y e ne
  have h := up d
  have l := rangeL (d:=d) (i:=j.val) (by omega)
  unfold L at l
  cases e <;> simp [price,toY,cost] at *
  all_goals first | omega | (rename_i i;have r := zpos i.val;split <;> omega)

theorem pathXY (i : Fin d) : Unique G price (V.X i) (V.Y i) [(V.X i,V.Y i)] := by
  apply extend (admissY i) (by simp [toY]) (.xy _) (trivialPath _)
  intro y e ne
  have z1 := zpos i
  cases e <;> simp [price,toY,cost] at * <;> omega

theorem pathDY (i : Fin d) : Unique G price (D i) (V.Y i) [(D i,V.Y i)] := by
  apply extend (admissY i) (by simp [toY]) (.dy _) (trivialPath _)
  intro y e ne
  have l := rangeL (d:=d) (i:=i.val) (by omega)
  cases e <;> simp [price,toY,cost] at * <;> omega

theorem pathBY (i : Fin d) :
    Unique G price B (V.Y i) (Two B (V.X i) (V.Y i)) := by
  apply extend (admissY i) (by simp [toY]) (.bx _) (pathXY i)
  intro y e ne
  have h := up d
  have z1 := zpos i
  cases e <;> simp [price,toY,cost] at *
  all_goals first | omega | (rename_i j;have r := rangeL (d:=d) (i:=j.val) (by omega);omega) |
    (split; (exfalso; apply ne; exact (by symm;assumption));omega)

theorem pathDT (i : Fin d) (j : Fin (d+1)) :
    Unique G price (D i) (T j) (Two (D i) B (T j)) := by
  apply extend (admissT j) (by simp [toT]) (.db _) (pathBT j)
  intro y e ne
  have h := up d
  have l := rangeL (d:=d) (i:=j.val) (by omega)
  have r := rangeL (d:=d) (i:=i.val) (by omega)
  cases e <;> simp [price,toT,cost] at * <;> omega

theorem pathXT (i : Fin d) (j : Fin (d+1)) :
    Unique G price (V.X i) (T j) (Two (V.X i) A (T j)) := by
  apply extend (admissT j) (by simp [toT]) (.xa _) (pathAT j)
  intro y e ne
  have h := up d
  cases e <;> simp [price,toT,cost] at * <;> omega

theorem valid (d : ℕ) : Valid (price (d:=d)) := by
  refine ⟨pathA,pathBT 0,?_,?_⟩
  · intro j
    apply extend (admissT j) (by simp [toT]) (.sa _) (pathAT j)
    intro y e ne
    cases e <;> simp [price,toT,cost] at * <;> omega
  · intro i
    have e := zstep i.val
    have q := zpos i.val
    refine ⟨?_,?_,?_,?_,?_⟩
    · apply extend (admissY i) (by simp [toY]) (.sb _) (pathBY i)
      intro y g ne
      cases g <;> simp [Two,price,toY,cost,L] at * <;> omega
    · apply extend (admissY i) (by simp [toY]) (.ua _) (pathAY i)
      intro y g ne
      cases g <;> simp [price,toY,cost,L] at * <;> omega
    · apply extend (admissT i.succ) (by simp [toT]) (.ud _) (pathDT i _)
      intro y g ne
      cases g <;> simp [Two,price,toT,cost,L] at * <;> omega
    · apply extend (admissY i) (by simp [toY]) (.vd _) (pathDY i)
      intro y g ne
      cases g <;> simp [price,toY,cost,L] at * <;> omega
    · apply extend (admissT i.castSucc) (by simp [toT]) (.vx _) (pathXT i _)
      intro y g ne
      cases g <;> simp [Two,price,toT,cost,L] at * <;> omega
#print axioms valid
end BitScale.WidthThree
