import Sampling
namespace BitScale.Sampling
open Finset Real
variable {X J I P Ω F : Type} [Fintype X] [Fintype J] [Fintype I] [Fintype P] [Fintype Ω] [Fintype F]

noncomputable def sqLen (v : X → ℝ) := ∑ i, (v i)^2
noncomputable def avg (f : Ω → ℝ) := (∑ r, f r)/(Fintype.card Ω : ℝ)
theorem nn (u : X → ℝ) : 0 ≤ sqLen u := sum_nonneg fun _ _ => sq_nonneg _
theorem poscard (X : Type) [Fintype X] [Nonempty X] : 0 < (Fintype.card X:ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos
theorem mono {g h : Ω → ℝ} (le : ∀ ω,g ω ≤ h ω) : avg g ≤ avg h :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => le x) (by positivity)
theorem constAvg [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (poscard Ω).ne']
theorem sumAvg (f : X → Ω → ℝ) : avg (fun ω => ∑ x, f x ω) = ∑ x, avg (f x) := by
  simp only [avg,div_eq_mul_inv,←sum_mul]
  rw [sum_comm]
theorem avgLinear (f : Ω → ℝ) (c : ℝ) : avg (fun ω => f ω*c) = avg f*c := by
  rw [avg,avg,←sum_mul,div_mul_eq_mul_div]
theorem centerVar [Nonempty Ω] (f : Ω → ℝ) :
    avg (fun ω => (f ω - avg f)^2) ≤ avg (fun ω => (f ω)^2) := by
  have e (ω) : (f ω - avg f)^2 = (f ω)^2 - f ω * (2*avg f) + (avg f)^2 := by ring
  simp only [e]
  simp only [avg,sum_add_distrib,sum_sub_distrib,←sum_mul,sum_const,card_univ,nsmul_eq_mul]
  have p := poscard Ω
  field_simp
  nlinarith [sq_nonneg (∑ i, f i)]

abbrev Op (X : Type) := (X → ℝ) → (X → ℝ) → ℝ
noncomputable def basis [DecidableEq X] (i : X) (j : X) : ℝ := if i=j then 1 else 0
def Bi [DecidableEq X] (B : Op X) :=
  ∀ u v, B u v = ∑ i, B u (basis i)*v i ∧
         B u v = ∑ i, B (basis i) v*u i
def Bounded (B : Op X) (k : ℝ) := ∀ u v, (B u v)^2 ≤ k^2*sqLen u*sqLen v

theorem actionBound [DecidableEq X] {B : Op X} {k : ℝ} (rep : Bi B)
    (bd : Bounded B k) (u : X → ℝ) : sqLen (fun i => B u (basis i)) ≤ k^2*sqLen u := by
  let v := fun i => B u (basis i)
  have eq : B u v = sqLen v := by
    rw [(rep u v).1]
    simp [sqLen,v,sq]
  have ht := bd u v
  rw [eq,sq] at ht
  rcases (nn v).eq_or_lt with e|e
  · change sqLen v ≤ _
    rw [←e]; exact mul_nonneg (sq_nonneg _) (nn _)
  · exact le_of_mul_le_mul_right ht e

theorem avgSquare [Nonempty Ω] (g : Ω → ℝ) : (avg g)^2 ≤ avg (fun ω => g ω ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset Ω) (fun _ => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ] at h
  have p := poscard Ω
  unfold avg
  field_simp
  linarith

noncomputable def centered (B : Ω → Op X) (ω : Ω) : Op X :=
  fun u v => B ω u v - avg (fun r => B r u v)

theorem centerBi [DecidableEq X] {B : Ω → Op X} (rep : ∀ ω, Bi (B ω)) (ω : Ω) :
    Bi (centered B ω) := by
  intro u v
  constructor
  · unfold centered
    simp only [sub_mul, sum_sub_distrib,← avgLinear]
    rw [←sumAvg (fun i r => B r u (basis i)*v i)]
    simp_rw [← fun r => (rep r u v).1]
  · unfold centered
    simp only [sub_mul, sum_sub_distrib,← avgLinear]
    rw [←sumAvg (fun i r => B r (basis i) v*u i)]
    simp_rw [← fun r => (rep r u v).2]

theorem centerBound [Nonempty Ω] {B : Ω → Op X} {k : ℝ}
    (bd : ∀ ω, Bounded (B ω) k) (ω : Ω) :
    Bounded (centered B ω) (2*k) := by
  intro u v
  have m := ((avgSquare (fun r => B r u v)).trans (mono fun r => bd r u v)).trans_eq
    (constAvg _)
  unfold centered
  linarith only [bd ω u v,m,sq_nonneg (B ω u v + avg (fun r => B r u v))]

theorem centerAction [DecidableEq X] [Nonempty Ω] (B : Ω → Op X) (u : X → ℝ) :
    avg (fun ω => sqLen (fun i => centered B ω u (basis i))) ≤
    avg (fun ω => sqLen (fun i => B ω u (basis i))) := by
  unfold sqLen centered
  rw [sumAvg (fun i ω => (B ω u (basis i) - avg (fun r => B r u (basis i)))^2),
      sumAvg (fun i ω => B ω u (basis i)^2)]
  exact sum_le_sum fun i _ => centerVar (fun ω => B ω u (basis i))
#print axioms centerBound
#print axioms centerAction
end BitScale.Sampling
