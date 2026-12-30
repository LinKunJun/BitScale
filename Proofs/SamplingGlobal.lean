import SamplingMass
import FractionBudget
import ProjectedLayers

namespace BitScale.Sampling
set_option synthInstance.maxSize 512
open Finset Real KleinSwap

variable {V U I : Type}

structure Request (V : Type) where
  s : V
  t : V
  path : Route V

def Wins (G : V → V → Prop) (w : Edge V → ℤ) (r : Request V) :=
  Optimal G w r.s r.t r.path

def LocalCopy (G : V → V → Prop) (H : U → U → Prop) (up : V → U)
    (p : Request V) (q : Request U) :=
  Walk G p.s p.t p.path ∧
  ∃ l r, Walk H q.s (up p.s) l ∧ Walk H (up p.t) q.t r ∧
    q.path = l ++ (p.path.map (fun e => (up e.1,up e.2))) ++ r

def restrict (up : V → U) (w : Edge U → ℤ) (e : Edge V) := w (up e.1,up e.2)

theorem localWinner {G : V → V → Prop} {H : U → U → Prop} {up : V → U}
    (inc : ∀ x y, G x y → H (up x) (up y))
    {p : Request V} {q : Request U} (copy : LocalCopy G H up p q)
    {w : Edge U → ℤ} (win : Wins H w q) : Wins G (restrict up w) p := by
  obtain ⟨localWalk,l,r,pre,post,eq⟩ := copy
  refine ⟨localWalk,fun c h => ?_⟩
  have lift {x y t} (e : Walk G x y t) :
      Walk H (up x) (up y) (t.map fun e => (up e.1,up e.2)) := by
    induction e with
    | nil => exact .nil _
    | step arc _ ih => exact .step (inc _ _ arc) ih
  have a := win.2 _ ((pre.join (lift h)).join post)
  rw [eq] at a
  simp only [cost_join,add_le_add_iff_right,add_le_add_iff_left] at a
  unfold restrict
  simpa only [cost,List.map_map,Function.comp_def] using a

variable {A D B X C Y K R P J F : Type}
variable [Fintype A] [Fintype D] [Fintype B] [Fintype X] [Fintype C] [Fintype Y]
    [Nonempty A] [Nonempty D] [Nonempty X] [Nonempty Y] [Nonempty B] [Nonempty C]
    [DecidableEq A] [DecidableEq D] [DecidableEq B] [DecidableEq X] [DecidableEq C] [DecidableEq Y]

abbrev Label6 (A D B X C Y : Type) := Label A D B X C Y
noncomputable def epsilon (A D : Type) [Fintype A] [Fintype D] (d : ℕ) :=
  1 / (((4:ℝ)*32^d)^2 * ((Fintype.card A:ℝ)+Fintype.card D))

noncomputable def failureFlags (G : V → V → Prop) (w : Edge V → ℤ) (r : I → Request V) (i : I) :=
  by classical exact decide (¬ Wins G w (r i))

open BitScale.Fraction in
theorem heavy {E E' : Type} [Fintype E] [Fintype E'] [Nonempty E] [Nonempty E']
    {P : Box (B × X) E} {Q : Box (C × Y) E'}
    (bad : Label A D B X C Y → Bool)
    (d b : ℕ) (sr : Strong P d) (sc : Strong Q d)
    (s : B × X → Fraction.Row) (a : B × X → C × Y → Cell) (peak : ℤ)
    (rk : ∀ i, i ∉ missRows bad → totalRow (s i) peak)
    (cl : ∀ i, i ∉ missRows bad → ∀ j, j ∉ missCells bad i → completed (s i) (a i j))
    (inside : ∀ i, i ∉ missRows bad → ∀ j k, j ∉ missCells bad i → k ∉ missCells bad i → Q.adj j k →
      Fraction.cross (a i j).g (a i k).v (s i).z)
    (outside : ∀ i j, i ∉ missRows bad → j ∉ missRows bad → P.adj i j → forward (s i) (s j))
    (exponent : b*(8^d)^2 ≤ Fintype.card (B × X) * (Fintype.card (C × Y) - 8^d))
    (small : peak < 2^b) :
    epsilon A D d ≤ ∑ i ∈ univ.filter (fun i => bad i = true), probabilityMass i := by
  have ha := poscard A
  apply le_of_lt
  apply failedMass bad probabilityMass _ d (by positivity) _ _ sr sc s a peak rk cl inside outside b exponent small
  · intro x i; simp only [probabilityMass,Fintype.card_prod,Nat.cast_mul,mul_assoc]
  · intro x i j; simp only [probabilityMass,Fintype.card_prod,Nat.cast_mul,mul_assoc]

variable [Fintype R] [Fintype P] [Fintype F] [Fintype K]
    [DecidableEq R] [DecidableEq P] [DecidableEq F] [Nonempty R] [Nonempty F] [Nonempty K]

abbrev Rand (R A D B C K X : Type) := R → Draw A D B C K X

noncomputable def loadFactor (A D B C : Type) [Fintype A] [Fintype D] [Fintype B] [Fintype C] :=
  ((Fintype.card A:ℝ)+Fintype.card D)*Fintype.card B*Fintype.card C

theorem sampledLabels
    (bern : Tropp F (Rand R A D B C K X) (P × Label A D B X C Y))
    (motion : R → F → Motion K X Y) (line : R → F → P)
    (η δ S : ℝ) (hp : 0 < η) (hd : 0 < δ) (hs : 0 < S)
    (small : η^2*δ/8 ≤ loadFactor A D B C)
    (layers : Fintype.card R = ⌊4/(η^2*δ)⌋₊ + 1)
    (hS : 16*(loadFactor A D B C/(η^2*δ/8))^2 *
      log (8*(Fintype.card R:ℝ)^3*S*Fintype.card (Label A D B X C Y)) ≤ S)
    (dim : (Fintype.card P:ℝ) = 2*Fintype.card R*S)
    (lines : (Fintype.card F:ℝ) = Fintype.card R*S^2)
    (degree : ∀ x v, ((univ.filter (fun f => line x f = v)).card:ℝ) ≤ S) :
    ∃ σ : F → Rand R A D B C K X, ∀ bad : R → P → Label A D B X C Y → Bool,
      (∀ x v, η ≤ ∑ i ∈ univ.filter (fun i => bad x v i = true), probabilityMass i) →
      ∀ good : Finset (F × X × Y),
      (∀ z ∈ good, ∀ x, bad x (line x z.1) (assign (motion x z.1) (σ z.1 x) z.2) = false) →
      (good.card:ℝ) < δ * Fintype.card (F × X × Y) := by
  let L := fun (x : R) (f : F) (d : Draw A D B C K X) (j : X × Y) => assign (motion x f) d j
  have a := poscard A;have b := poscard B;have c := poscard C
  obtain ⟨x⟩ := (inferInstance : Nonempty R)
  obtain ⟨f⟩ := (inferInstance : Nonempty F)
  exact sampling bern probabilityMass (fun x f (s : Rand R A D B C K X) j => L x f (s x) j)
    line η δ S _ hp hd hs (by unfold loadFactor; positivity) small layers hS dim lines
    (normalized (motion x f)) massPositive
    (independentTables probabilityMass L (fun x f => marginal (motion x f)))
    (fun x f s => labelLoad (motion x f) (s x)) degree

#print axioms sampledLabels
#print axioms heavy
#print axioms localWinner
end BitScale.Sampling
