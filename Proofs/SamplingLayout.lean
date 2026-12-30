import SamplingSafe
namespace BitScale.Sampling
open Projected KleinSwap
variable {R S : ℕ} {X V : Type} [AddCommGroup X] {Y : X → Prop}
set_option synthInstance.maxSize 1024

def intercept (f : Line R S) : ℤ := f.1.val
def slope (f : Line R S) : ℤ := f.2.val+1

theorem coords (f : Line R S) (i : Fin R) :
    ((height i f).val:ℤ) = intercept f + slope f * (i.val:ℤ) := by
  simp [height,intercept,slope]

def locate (z : Line R S × Fin R) := (intercept z.1,slope z.1,z.2.val)

theorem locInj : Function.Injective (locate (R:=R) (S:=S)) := by
  rintro ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩ eq
  simp [locate,intercept,slope] at eq
  simp only [Prod.mk.injEq];exact ⟨⟨Fin.ext eq.1,Fin.ext eq.2.1⟩,Fin.ext eq.2.2⟩

abbrev Host (R S : ℕ) (V : Type) := Fin R × Fin (2*R*S) × V

def inc (u : Host R S V) : Site V := (u.1.val,(u.2.1.val:ℤ),u.2.2)

theorem incInj : Function.Injective (inc (R:=R) (S:=S) (V:=V)) := by
  rintro ⟨i,j,v⟩ ⟨k,l,u⟩ eq
  simp [inc] at eq
  exact Prod.ext (Fin.ext eq.1) (Prod.ext (Fin.ext eq.2.1) eq.2.2)

def put (x : Fin R) (i : Fin (2*R*S)) (v : V) : Host R S V := (x,i,v)

variable [NeZero R] [NeZero S]
def shrink (u : Site V) : Host R S V :=
  (⟨u.1%R,Nat.mod_lt _ (NeZero.pos _)⟩,
    ⟨u.2.1.toNat%(2*R*S),Nat.mod_lt _ (by exact Nat.mul_pos (Nat.mul_pos (by decide) (NeZero.pos R)) (NeZero.pos S))⟩,u.2.2)

theorem retained (f : Line R S) (i : Fin R) (v : V) :
    shrink (R:=R) (S:=S) (System.up i.val (intercept f+slope f*i.val) v) =
      put i (height i f) v := by
  rw [←coords f i]
  simp [shrink,System.up,put,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt (height i f).isLt]

theorem putEq (f : Line R S) (i : Fin R) :
    (shrink (R:=R) (S:=S) (V:=V)) ∘ System.up i.val (intercept f+slope f*i.val) =
      put i (height i f) := funext fun v => retained f i v

theorem fixLine {k : ℕ} (f : Line (k+1) S) (x : Site V)
    (ok : System.Within (fun i => intercept f+slope f*i) k x) :
    inc (shrink (R:=k+1) (S:=S) x) = x := by
  obtain ⟨i,h,v⟩ := x
  have lt : i < k+1 := Nat.lt_succ_of_le ok.1
  have eq : h = intercept f+slope f*i := ok.2
  subst h
  let u : Fin (k+1) := ⟨i,lt⟩
  change inc (shrink (R:=k+1) (S:=S) (System.up u.val _ v)) = _
  rw [retained]
  simp [inc,put,coords,u]

variable {A D B C : Type}
abbrev Page (A D B C X : Type) (Y : X → Prop) [AddCommGroup X] :=
  Draw A D B C (Affine Y) X

def role (u : Page A D B C X Y) : Setting A D B C := (u.1,u.2.1,u.2.2.1)
def pageFrame (u : Page A D B C X Y) : Frame X := frame u.2.2.2.1 u.2.2.2.2

def point (u : Page A D B C X Y) (i : ℕ) (x : X) (y : {z // Y z}) :=
  Projected.entry (pageFrame u) (Projected.track x y.val i)
def stride (u : Page A D B C X Y) (y : {z // Y z}) : {z // Y z} :=
  onSteps u.2.2.2.1 y

theorem pointShift (u : Page A D B C X Y) (i : ℕ) (x : X) (y : {z // Y z}) :
    Projected.output (pageFrame u) (Projected.track x y.val (i+1)) =
    point u i x y + ((stride u y).val + (stride u y).val) := by
  rw [trackStep,Projected.shift,add_assoc]
  rfl

theorem selectEq [Fintype (Affine Y)] (tr : TransitiveSteps Y)
    (u : Page A D B C X Y) (i : ℕ) (x : X) (y : {z // Y z}) :
    select (role u) (point u i x y) (stride u y) = assign (frameMotion tr i) u (x,y) := by
  obtain ⟨r,b,c,k,t⟩ := u
  cases r <;> rfl

variable (T : Packet A D B C X V Y)
def layout (f : ℤ → ℤ → ℕ → Page A D B C X Y) : System X V where
  F a l i := pageFrame (f a l i)
  L a l i := T.L (role (f a l i))
  E a l i := T.E (role (f a l i))
  D _ _ := T.G
  w _ _ := T.w

def leg (u : Page A D B C X Y) (i : ℕ) (x : X) (y : {z // Y z}) :=
  T.segment (role u) (point u i x y) (stride u y)

theorem layoutPositive (f : ℤ → ℤ → ℕ → Page A D B C X Y) (L : ℤ) (pl : 0 ≤ L)
    (i j) (e : (layout T f).graph i j) :
    0 < (layout T f).price L R (i,j) := by
  cases e with
  | flat i k x y h => simpa [System.price,layout] using T.pos x y h
  | jump i k l x y h =>
    simp only [System.price,Nat.left_eq_add,one_ne_zero,↓reduceIte]
    have a : 0 < (R:ℤ)*L + 1 := by nlinarith [mul_nonneg (show 0 ≤ (R:ℤ) by positivity) pl]
    have b : 0 < 1+(l-k)^2 := by nlinarith [sq_nonneg (l-k)]
    simpa [System.price] using mul_pos a b
#print axioms layoutPositive
end BitScale.Sampling
