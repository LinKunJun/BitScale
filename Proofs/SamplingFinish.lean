import SamplingGlobal
import FractionWalk

namespace BitScale.Sampling
open Finset Real KleinSwap
set_option synthInstance.maxSize 512
variable {V U A D B X C Y K R P J F E E' : Type}
variable [Fintype A] [Fintype D] [Fintype B] [Fintype X] [Fintype C] [Fintype Y]
    [Nonempty A] [Nonempty D] [Nonempty X] [Nonempty Y] [Nonempty B] [Nonempty C]
    [DecidableEq A] [DecidableEq D] [DecidableEq B] [DecidableEq X] [DecidableEq C] [DecidableEq Y]
    [Fintype R] [Fintype P] [Fintype F] [Fintype K]
    [DecidableEq R] [DecidableEq P] [DecidableEq F] [Nonempty R] [Nonempty F] [Nonempty K]
    [Fintype E] [Fintype E'] [Nonempty E] [Nonempty E'] [Fintype V]

open Fraction in
structure LocalRules (G : V → V → Prop) (r : Label6 A D B X C Y → Request V)
    (rows : Box (B × X) E) (cells : Box (C × Y) E') where
  roots : B × X → Roots V
  nodes : B × X → RowNodes V
  cols : B × X → C × Y → ColNodes V
  rk : ∀ w i, i ∉ missRows (failureFlags G w r) → rowRequests G w (roots i) (nodes i)
  cl : ∀ w i, i ∉ missRows (failureFlags G w r) → ∀ j, j ∉ missCells (failureFlags G w r) i →
    cellRequests G w (roots i) (nodes i) (cols i j)
  inside : ∀ w i, i ∉ missRows (failureFlags G w r) → ∀ j k,
    j ∉ missCells (failureFlags G w r) i → k ∉ missCells (failureFlags G w r) i → cells.adj j k →
    crossRequests G w (roots i) (cols i j).g (cols i k).v (nodes i).z
  outside : ∀ w i j, i ∉ missRows (failureFlags G w r) → j ∉ missRows (failureFlags G w r) →
    rows.adj i j → outerRequests G w (roots i) (roots j) (nodes i) (nodes j)

theorem localMass {G : V → V → Prop} {r : Label A D B X C Y → Request V}
    {rows : Fraction.Box (B × X) E} {cells : Fraction.Box (C × Y) E'}
    (rules : LocalRules G r rows cells)
    {d b : ℕ} (sr : Fraction.Strong rows d) (sc : Fraction.Strong cells d)
    (exponent : b*(8^d)^2 ≤ Fintype.card (B × X) * (Fintype.card (C × Y) - 8^d))
    {w} (fit : Fits G w b) :
    epsilon A D d ≤ ∑ i ∈ univ.filter (fun i => failureFlags G w r i = true), probabilityMass i := by
  have ha := poscard A
  apply le_of_lt
  apply Fraction.localFailure _ probabilityMass _ d (by positivity) _ _ sr sc
    rules.roots rules.nodes rules.cols (rules.rk w) (rules.cl w)
    (rules.inside w) (rules.outside w) b exponent fit
  · intro x i; simp only [probabilityMass,Fintype.card_prod,Nat.cast_mul,mul_assoc]
  · intro x i j; simp only [probabilityMass,Fintype.card_prod,Nat.cast_mul,mul_assoc]

def Pick (motion : R → F → Motion K X Y) (σ : F → Rand R A D B C K X)
    (x : R) (z : F × X × Y) : Label A D B X C Y :=
    assign (motion x z.1) (σ z.1 x) z.2

/-- A single table rules out every cheap integer realization even after
the realization has seen the table. Incidence and subpath conditions are
given explicitly, and may depend on the chosen table. -/
theorem globalFailure
    (bern : Tropp F (Rand R A D B C K X) (P × Label A D B X C Y))
    (motion : R → F → Motion K X Y) (line : R → F → P)
    (δ S : ℝ) (d b : ℕ) (hd : 0 < δ) (hs : 0 < S)
    (small : (epsilon A D d)^2*δ/8 ≤ loadFactor A D B C)
    (layers : Fintype.card R = ⌊4/((epsilon A D d)^2*δ)⌋₊ + 1)
    (hS : 16*(loadFactor A D B C/((epsilon A D d)^2*δ/8))^2 *
      log (8*(Fintype.card R:ℝ)^3*S*Fintype.card (Label A D B X C Y)) ≤ S)
    (dim : (Fintype.card P:ℝ) = 2*Fintype.card R*S)
    (lines : (Fintype.card F:ℝ) = Fintype.card R*S^2)
    (degree : ∀ x v, ((univ.filter (fun f => line x f = v)).card:ℝ) ≤ S)
    {rows : Fraction.Box (B × X) E} {cells : Fraction.Box (C × Y) E'}
    (sr : Fraction.Strong rows d) (sc : Fraction.Strong cells d)
    (exponent : b*(8^d)^2 ≤ Fintype.card (B × X) * (Fintype.card (C × Y) - 8^d)) :
    ∃ σ : F → Rand R A D B C K X,
    ∀ (G : R → P → V → V → Prop) (r : R → P → Label A D B X C Y → Request V)
      (_ : ∀ x v, LocalRules (G x v) (r x v) rows cells)
      (H : U → U → Prop) (q : F × X × Y → Request U) (up : R → P → V → U),
      (∀ x v i j, G x v i j → H (up x v i) (up x v j)) →
      (∀ x z, LocalCopy (G x (line x z.1)) H (up x (line x z.1))
        (r x (line x z.1) (Pick motion σ x z)) (q z)) →
      ∀ w, Fits H w b → ∀ good : Finset (F × X × Y),
        (∀ z ∈ good, Wins H w (q z)) → (good.card:ℝ) < δ * Fintype.card (F × X × Y) := by
  classical
  have ha := poscard A;have hb := poscard B;have hc := poscard C
  have ep : 0 < epsilon A D d := by unfold epsilon;positivity
  obtain ⟨σ,uniform⟩ := sampledLabels bern motion line _ δ S ep hd hs small layers hS dim lines degree
  refine ⟨σ,?_⟩
  intro G r rules H q up inc copies w fit good won
  let localW := fun x v => restrict (up x v) w
  let bad := fun x v => failureFlags (G x v) (localW x v) (r x v)
  apply uniform bad _ good
  · intro z hz x
    have pass := localWinner (inc _ _) (copies x z) (won z hz)
    exact decide_eq_false (not_not.mpr pass)
  · intro x v
    exact localMass (rules x v) sr sc exponent (w:=localW x v)
      (fun i j h => fit _ _ (inc _ _ _ _ h))
#print axioms globalFailure
end BitScale.Sampling
