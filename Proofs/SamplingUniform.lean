import SamplingBernstein
namespace BitScale.Sampling
open Finset Real
variable {R T I P J F Ω : Type} [Fintype R] [Fintype I] [Fintype P]
    [Fintype J] [Fintype F] [Fintype Ω] [DecidableEq F] [DecidableEq I] [DecidableEq P]

noncomputable def mean (p g : I → ℝ) := ∑ i, p i * g i
noncomputable def diff (p g : I → ℝ) (i : I) := g i - mean p g
noncomputable def scaled (p : I → ℝ) (g : P → I → ℝ) (u : P × I) :=
  √(p u.2) * diff p (g u.1) u.2

def Law (p : I → ℝ) (A : R → F → Ω → J → I) :=
  ∀ x y, x ≠ y → ∀ f j (g h : I → ℝ),
    avg (fun ω => g (A x f ω j)*h (A y f ω j)) = mean p g * mean p h

theorem centerMean {p : I → ℝ} (unit : ∑ i, p i = 1) (g : I → ℝ) :
    mean p (diff p g) = 0 := by
  change ∑ i, p i * (g i - mean p g) = 0
  simp only [mul_sub,sum_sub_distrib,←sum_mul,unit,one_mul]
  exact sub_self _

theorem centerRange {p g : I → ℝ} (unit : ∑ i, p i = 1) (pos : ∀ i, 0 < p i)
    (rng : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (i) : (diff p g i)^2 ≤ 1 := by
  have hi : mean p g ≤ 1 := (sum_le_sum (s:=univ)
    (fun j _ => mul_le_of_le_one_right (pos j).le (rng j).2)).trans_eq unit
  have lo : 0 ≤ mean p g := sum_nonneg fun j _ => mul_nonneg (pos j).le (rng j).1
  have e : -1 ≤ diff p g i ∧ diff p g i ≤ 1 := by unfold diff;constructor <;> linarith [(rng i).1,(rng i).2]
  nlinarith [e.1,e.2]

theorem scaledBound {p : I → ℝ} (g : P → I → ℝ) (unit : ∑ i, p i = 1)
    (pos : ∀ i, 0 < p i) (rng : ∀ v i, 0 ≤ g v i ∧ g v i ≤ 1) :
    sqLen (scaled p g) ≤ Fintype.card P := by
  rw [rowSum]
  have h (v : P) : sqLen (row (scaled p g) v) ≤ 1 := by
    apply le_trans _ unit.le
    apply sum_le_sum
    intro i _
    simp only [row,scaled,mul_pow,sq_sqrt (pos i).le]
    exact mul_le_of_le_one_right (pos i).le (centerRange unit pos (rng v) i)
  simpa using sum_le_sum (s:=univ) (fun v _ => h v)

theorem cancelBlock {p : I → ℝ} (pos : ∀ i, 0 < p i) (A B : J → I)
    (a b : P) (g h : P → I → ℝ) :
    block p A B a b (scaled p g) (scaled p h) =
      ∑ j, diff p (g a) (A j)*diff p (h b) (B j) := by
  apply sum_congr rfl
  intro j _
  simp only [block,scaled,mul_div_cancel_left₀ _ (sqrt_pos_of_pos (pos _)).ne']

theorem centerBlock {p : I → ℝ} (unit : ∑ i, p i = 1) (pos : ∀ i, 0 < p i)
    {A : R → F → Ω → J → I} (law : Law p A)
    (a : R → F → P) (x y : R) (ne : x ≠ y)
    (f : F) (ω : Ω) (g h : P → I → ℝ) :
    matrices p (A x) (A y) (a x) (a y) f ω (scaled p g) (scaled p h) =
      ∑ j, diff p (g (a x f)) (A x f ω j) * diff p (h (a y f)) (A y f ω j) := by
  unfold matrices centered
  dsimp only
  simp_rw [cancelBlock pos]
  rw [sumAvg (fun j w => diff p (g (a x f)) (A x f w j) * diff p (h (a y f)) (A y f w j))]
  have z (j : J) : avg (fun w => diff p (g (a x f)) (A x f w j) *
      diff p (h (a y f)) (A y f w j)) = 0 := by
    rw [law x y ne f j _ _,centerMean unit,zero_mul]
  simp_rw [z]
  simp

theorem uniformEstimate [DecidableEq R] [Nonempty R] [Nonempty J] [Nonempty F]
    {p : I → ℝ} (unit : ∑ i, p i = 1) (pos : ∀ i, 0 < p i)
    {A : R → F → Ω → J → I} (law : Law p A)
    {a : R → F → P} {η δ τ S : ℝ} (hs : 0 < S) (hp : 0 < η) (hd : 0 < δ)
    (dim : (Fintype.card P:ℝ) = 2*Fintype.card R*S)
    (lines : (Fintype.card F:ℝ) = Fintype.card R*S^2)
    (ht : τ = η^2*δ/8) (long : 4 < (Fintype.card R:ℝ)*η^2*δ)
    {σ : F → Ω} (tb : TableBound p A a (τ*S*Fintype.card J/2) σ)
    (g : R → P → I → ℝ) (rng : ∀ x v i, 0 ≤ g x v i ∧ g x v i ≤ 1)
    (mass : ∀ x v, η ≤ mean p (g x v))
    (good : Finset (F × J)) (survives : ∀ z ∈ good, ∀ x, g x (a x z.1) (A x z.1 (σ z.1) z.2) = 0) :
    (good.card:ℝ) < δ * Fintype.card (F × J) := by
  let U := fun x (z : F × J) => diff p (g x (a x z.1)) (A x z.1 (σ z.1) z.2)
  refine survival U good η δ τ ht hp hd long Fintype.card_pos
    (fun x z => centerRange unit pos (rng x _) _) ?_ ?_
  · intro x y ne
    have t := tb x y ne (scaled p (g x)) (scaled p (g y))
    simp_rw [fun f => centerBlock unit pos law a x y ne f (σ f) (g x) (g y)] at t
    rw [Fintype.sum_prod_type]
    apply le_trans (le_trans (le_abs_self _) t)
    have b (u : R) := sqrt_le_sqrt (scaledBound (g u) unit pos (rng u))
    have tp : 0 ≤ τ := by rw [ht];positivity
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (b x) (by positivity))
      (b y) (sqrt_nonneg _) (by positivity))
    rw [mul_assoc,mul_self_sqrt (by positivity),dim,Fintype.card_prod,Nat.cast_mul,lines]
    exact le_of_eq (by ring)
  · intro z h x
    unfold U diff
    rw [survives z h x]
    linarith [mass x (a x z.1)]
#print axioms uniformEstimate
end BitScale.Sampling
