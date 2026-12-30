import OccJensen
import RotationScale
namespace BitScale.Occ
open Finset Real Rotation
noncomputable section

def bad (a : ℕ) := if 2 ≤ a then a else 0
def scale (b : ℝ) (a : ℕ) := b ^ (4*bad a)

/-- Entrywise expected logarithmic domination with zero targets allowed. -/
structure Gain (n : ℕ) (w : ℝ) (y : Bits → ℝ) : Prop where
  nn : 0 ≤ w
  out : ∀ v, 0 ≤ y v
  preserve : 0 < w → ∀ v, 0 < y v
  mean : 0 < w → log w ≤ avg n (fun v => log (y v))

theorem gainScale {n : ℕ} {w c : ℝ} {y : Bits → ℝ}
    (h : Gain n w y) (cp : 0 < c) : Gain n (c*w) (fun v => c*y v) := by
  refine ⟨mul_nonneg cp.le h.nn,fun v => mul_nonneg cp.le (h.out v),?_,?_⟩
  · intro p v; exact mul_pos cp (h.preserve (pos_of_mul_pos_right p cp.le) v)
  · intro p
    have t := pos_of_mul_pos_right p cp.le
    rw [log_mul cp.ne' t.ne']
    simp only [fun v => log_mul cp.ne' (h.preserve t v).ne',avgPlus,avgConst]
    exact add_le_add le_rfl (h.mean t)

theorem gainSum {I : Type} (s : Finset I) {n : ℕ} (w : I → ℝ) (y : I → Bits → ℝ)
    (h : ∀ i ∈ s, Gain n (w i) (y i)) :
    Gain n (∑ i ∈ s, w i) (fun v => ∑ i ∈ s, y i v) := by
  have nn (i) (hi : i ∈ s) := (h i hi).nn
  have out (i) (hi : i ∈ s) := (h i hi).out
  refine ⟨sum_nonneg nn,fun v => sum_nonneg (fun i hi => out i hi v),?_,
    logSum n s w y nn out (fun i hi => (h i hi).preserve) (fun i hi => (h i hi).mean)⟩
  intro p v
  have ex : ∃ i ∈ s, 0 < w i := by
    by_contra! fail
    exact (not_le.mpr p) (sum_nonpos fail)
  obtain ⟨i,m,pos⟩ := ex
  exact sum_pos' (fun j hj => out j hj v) ⟨i,m,(h i m).preserve pos v⟩

theorem pointwise {n : ℕ} {w : ℝ} {y : Bits → ℝ}
    (nn : 0 ≤ w) (le : ∀ v, w ≤ y v) : Gain n w y := by
  refine ⟨nn,fun v => nn.trans (le v),fun h v => h.trans_le (le v),?_⟩
  intro h
  have e := avgLe n (f:=fun _ => log w) (g:=fun v => log (y v))
    (fun v => log_le_log h (le v))
  rwa [avgConst] at e

def rotatedTarget (l t : List ℂ) (b : ℝ) :=
  Real.exp (Real.log b /4000)*gap 0 l + gap (l.getLast?.getD 0) t/b^3

theorem singleRow (α : ℂ) (unit : Complex.normSq α = 1)
    (small : Complex.normSq ((1+α)/2) ≤ 1/4)
    (l t : List ℂ) (b : ℝ) (bp : 0 < b) (big : 10000000 ≤ log b)
    (size : ((l++t).length:ℝ) ≤ b) (bl : b ≤ 32000000*t.length) :
    Gain l.length (rotatedTarget l t b) (S α l t) := by
  have nonnegTarget : 0 ≤ rotatedTarget l t b :=
    add_nonneg (mul_nonneg (exp_pos _).le (gapPos _ _)) (div_nonneg (gapPos _ _) (by positivity))
  have positive (p : 0 < rotatedTarget l t b) : 0 < energy (l++t) := by
    by_contra! no
    have e := gapUpper 0 (l++t)
    rw [gapAppend] at e
    simp only [map_zero,mul_zero,zero_add] at e
    have a := gapPos l 0
    have c := gapPos t (l.getLast?.getD 0)
    have x : gap 0 l = 0 := by linarith
    have y : gap (l.getLast?.getD 0) t = 0 := by linarith
    simp [rotatedTarget,x,y] at p
  refine ⟨nonnegTarget,fun v => (workPos α v l []).trans (SgeWork α l t v),?_,?_⟩
  · intro p v
    have ge : 1 ≤ b := by linarith [log_le_sub_one_of_pos bp]
    exact pos_of_mul_pos_right ((positive p).trans_le (inverse α unit l t v b ge size)) (by positivity)
  · intro p
    exact randomRotation α unit small l t (positive p) b bp big size bl

/-- The alternative for one selected row is the scalar evaluation of
the row operation on its determinant cofactors. For several selected
rows the required deterministic inequality follows from the exterior
power bound. Classical SVD: ‖⋀ᵃT‖² ≤ ‖T‖^(2a), cf. Horn & Johnson,
Topics in Matrix Analysis, §3.3. -/
def Pattern (n a : ℕ) (b : ℝ) (w : ℝ) (y : Bits → ℝ) : Prop :=
  (a = 0 ∧ ∀ v, w = y v) ∨
  (a = 1 ∧ ∀ v, w ≤ y v) ∨
  (a = 1 ∧ ∃ (α : ℂ) (l t : List ℂ),
      Complex.normSq α = 1 ∧ Complex.normSq ((1+α)/2) ≤ 1/4 ∧ n = l.length ∧
      ((l++t).length:ℝ) ≤ b ∧ b ≤ 32000000*t.length ∧ w = rotatedTarget l t b ∧ y = S α l t) ∨
  (2 ≤ a ∧ ∀ v, w ≤ (b^2)^(2*a) * y v)

theorem columnBlock {n a : ℕ} {b w : ℝ} {y : Bits → ℝ} (bp : 0 < b)
    (big : 10000000 ≤ log b) (nn : 0 ≤ w) (h : Pattern n a b w y) :
    Gain n (w / scale b a) y := by
  rcases h with ⟨rfl,eq⟩|⟨rfl,eq⟩|⟨rfl,α,l,t,unit,small,rfl,size,bl,rfl,rfl⟩|⟨ha,eq⟩
  · simpa [scale,bad] using (pointwise (n:=n) nn (fun v => (eq v).le))
  · simpa [scale,bad] using (pointwise (n:=n) nn eq)
  · simpa [scale,bad] using singleRow α unit small l t b bp big size bl
  · unfold scale bad
    rw [ite_eq_left ha]
    apply pointwise (div_nonneg nn (by positivity))
    intro v
    apply (div_le_iff₀ (by positivity : 0 < b^(4*a))).mpr
    rw [mul_comm]
    have t := eq v
    rw [←pow_mul,show 2*(2*a) = 4*a by omega] at t
    exact t

#print axioms columnBlock
#print axioms gainSum
end
end BitScale.Occ
