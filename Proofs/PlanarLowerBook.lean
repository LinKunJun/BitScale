import PlanarLowerBags

namespace BitScale
/-- A two-page book drawing. Vertices appear on the real axis in the given
order. For each unordered edge, draw a semicircle on its designated side
of the axis. Strict interleaving on that side is forbidden. This is a
combinatorial planarity certificate (the standard two-page book model). -/
def TwoPages {V : Type} (G : V → V → Prop) :=
  ∃ (p : V → ℕ) (page : ℕ → ℕ → Bool),
  Function.Injective p ∧ (∀ x y, G x y → p x ≠ p y) ∧
  ∀ x y u v, G x y → G u v →
    let a := min (p x) (p y)
    let b := max (p x) (p y)
    let c := min (p u) (p v)
    let d := max (p u) (p v)
    page a b = page c d → ¬(a < c ∧ c < b ∧ b < d)

theorem twoPagesOf {V : Type} (G : V → V → Prop) (p : V → ℕ) (P Q : ℕ → ℕ → Prop)
    (inj : Function.Injective p)
    (loop : ∀ x y, G x y → x ≠ y)
    (edges : ∀ x y, G x y →
      P (min (p x) (p y)) (max (p x) (p y)) ∨ Q (min (p x) (p y)) (max (p x) (p y)))
    (upper : ∀ a b c d, P a b → P c d → ¬(a < c ∧ c < b ∧ b < d))
    (lower : ∀ a b c d, Q a b → Q c d → ¬(a < c ∧ c < b ∧ b < d)) :
    TwoPages G := by
  classical
  refine ⟨p,fun a b => decide (P a b),inj,fun x y g e => loop x y g (inj e),?_⟩
  intro x y u v h g a b c d same
  have first : P a b ∨ Q a b := edges _ _ h
  have last : P c d ∨ Q c d := edges _ _ g
  have t : P a b ↔ P c d := by simpa using same
  by_cases e : P a b
  · exact upper _ _ _ _ e (t.mp e)
  · exact lower _ _ _ _ (first.resolve_left e) (last.resolve_left (mt t.mpr e))

namespace Chain
open V
variable {d : ℕ}
def place : V d → ℕ
| a => 0
| b i => 3*i.val + 2
| m i false => 3*i.val + 4
| m i true => 3*i.val + 6

def up (x y : ℕ) := x=0 ∨ y=x+1
def down (x y : ℕ) := x%3=2 ∧ y=x+3

theorem book (d : ℕ) : TwoPages (G (d:=d)) := by
  apply twoPagesOf G place up down
  · rintro (_|i|⟨i,_|_⟩) (_|j|⟨j,_|_⟩) h <;> simp [place] at * <;> omega
  · intro x y e
    cases e <;> simp [Fin.ext_iff]
  · intro x y e
    cases e with
    | first | first' => simp [place,up]
    | next i | back i => right; simp [place,down]; omega
    | ma i j | am i j | mb i j | bm i j => cases j <;> left <;> simp [place,up] <;> omega
  · unfold up; intros;omega
  · unfold down; intros;omega
#print axioms book
end Chain

namespace WidthThree
open V
variable {d : ℕ}

def place : V d → ℕ
| A => 0
| B => 5*(2*d+2)
| V.X i => 5*i.val + 1
| V.Y i => 5*i.val + 2
| t i => 5*i.val + 3
| D i => 5*i.val + 4
| s i => 5*i.val + 5
| S i => 5*(d+i.val) + 1
| T i => 5*(d+i.val) + 4

def upper (x y : ℕ) :=
  x%5 ≠ 3 ∧ y%5 ≠ 3 ∧ (x=0 ∨ y=x+1 ∨ (y=x+2 ∧ (x+1)%5=3))
def lowerPage (M x y : ℕ) :=
  x%5 ≠ 2 ∧ y%5 ≠ 2 ∧ y ≤ M ∧ (y=M ∨ y=x+1 ∨ (y=x+2 ∧ (x+1)%5=2))

theorem book (d : ℕ) : TwoPages (G (d:=d)) := by
  apply twoPagesOf G place upper (lowerPage (5*(2*d+2)))
  · intro x y h
    cases x <;> cases y <;> simp [place] at * <;> omega
  · exact fun x y e h => (ne_of_lt (top e)) (congrArg level h)
  · intro x y e
    cases e with
    | ba => left; simp [upper,place]
    | sa i | at' i => left; unfold upper; simp only [place];omega
    | sb i | bt i => right; unfold lowerPage; simp only [place];omega
    | bx i | db i | vx i | vd i => right; unfold lowerPage; simp only [place];omega
    | xa i | xy i | ay i | dy i | ua i | ud i =>
      left; unfold upper; simp only [place];omega
  · unfold upper; intros; omega
  · unfold lowerPage; intros; omega
#print axioms book
end WidthThree
end BitScale
