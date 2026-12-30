import SamplingOp
namespace BitScale.Sampling
open Finset Real
variable {J I P Ω F : Type} [Fintype J] [Fintype I] [Fintype P] [Fintype Ω] [Fintype F]
variable [DecidableEq I] [DecidableEq P]

def Load (p : I → ℝ) (A : J → I) (k : ℝ) :=
  ∀ i, ((univ.filter (fun j => A j = i)).card:ℝ) ≤ k*p i

noncomputable def block (p : I → ℝ) (A B : J → I) (a b : P) : Op (P × I) :=
  fun u v => ∑ j, u (a,A j)/√(p (A j)) * (v (b,B j)/√(p (B j)))

theorem normInc {p : I → ℝ} {A : J → I} {k : ℝ}
    (pos : ∀ i, 0 < p i) (load : Load p A k) (u : I → ℝ) :
    ∑ j, (u (A j)/√(p (A j)))^2 ≤ k * sqLen u := by
  unfold sqLen
  rw [←sum_fiberwise univ A (fun j => (u (A j)/√(p (A j)))^2),mul_sum]
  refine sum_le_sum fun i _ => ?_
  have e : (∑ j ∈ univ.filter (fun j => A j = i), (u (A j)/√(p (A j)))^2) =
      ∑ _j ∈ univ.filter (fun j => A j = i), (u i/√(p i))^2 := by
    apply sum_congr rfl
    intro j hj
    rw [(mem_filter.mp hj).2]
  rw [e,sum_const,nsmul_eq_mul,div_pow,sq_sqrt (pos i).le,←mul_div_assoc]
  apply (div_le_iff₀ (pos i)).mpr
  linarith only [mul_le_mul_of_nonneg_right (load i) (sq_nonneg (u i))]

noncomputable def row (u : P × I → ℝ) (a : P) := fun i => u (a,i)

theorem blockBi (p : I → ℝ) (A B : J → I) (a b : P) : Bi (block p A B a b) := by
  intro u v
  constructor <;> unfold block <;> simp only [sum_mul] <;> rw [sum_comm (s:=univ) (t:=univ)
    (f:=fun (e : P × I) (j : J) => _)]
  all_goals
    apply sum_congr rfl
    intro j _
    simp [basis,ite_mul,mul_ite,ite_div,div_eq_mul_inv]
    <;> ring

theorem rowSum (u : P × I → ℝ) : sqLen u = ∑ a, sqLen (row u a) := by
  simp only [sqLen,row,Fintype.sum_prod_type]

theorem rowLe (u : P × I → ℝ) (a : P) : sqLen (row u a) ≤ sqLen u := by
  rw [rowSum u]
  exact single_le_sum (fun _ _ => nn _) (mem_univ _)

theorem localized {p : I → ℝ} {A B : J → I} {k : ℝ}
    (pos : ∀ i, 0 < p i) (ha : Load p A k) (hb : Load p B k)
    (a b : P) (u v : P × I → ℝ) :
    (block p A B a b u v)^2 ≤ k^2 * sqLen (row u a) * sqLen (row v b) := by
  have f := normInc pos ha (row u a)
  have g := normInc pos hb (row v b)
  have prod := mul_le_mul f g (sum_nonneg fun _ _ => sq_nonneg _)
    (le_trans (sum_nonneg fun _ _ => sq_nonneg _) f)
  unfold block
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (prod.trans_eq (by ring))

theorem blockBound {p : I → ℝ} {A B : J → I} {k : ℝ}
    (pos : ∀ i, 0 < p i) (ha : Load p A k) (hb : Load p B k)
    (a b : P) : Bounded (block p A B a b) k := by
  intro u v
  apply (localized pos ha hb a b u v).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rowLe u a) (sq_nonneg k))
    (rowLe v b) (nn _) (mul_nonneg (sq_nonneg k) (nn _))

theorem transpose (p : I → ℝ) (A B : J → I) (a b : P) (v u : P × I → ℝ) :
    block p A B a b v u = block p B A b a u v := by
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem blockAction {p : I → ℝ} {A B : J → I} {k : ℝ}
    (pos : ∀ i, 0 < p i) (ha : Load p A k) (hb : Load p B k)
    (a b : P) (u : P × I → ℝ) :
    sqLen (fun j => block p A B a b u (basis j)) ≤ k^2 * sqLen (row u a) := by
  let v := fun j => block p A B a b u (basis j)
  have e : block p A B a b u v = sqLen v := by
    rw [(blockBi p A B a b u v).1];simp [sqLen,v,sq]
  have h := (localized pos ha hb a b u v).trans
    (mul_le_mul_of_nonneg_left (rowLe v b) (mul_nonneg (sq_nonneg k) (nn _)))
  rw [e,sq] at h
  rcases (nn v).eq_or_lt with l|l
  · change sqLen v ≤ _
    rw [←l];exact mul_nonneg (sq_nonneg _) (nn _)
  · exact le_of_mul_le_mul_right h l

theorem variance [Nonempty Ω] (p : I → ℝ) (A B : F → Ω → J → I) (a b : F → P)
    (S k : ℝ) (pos : ∀ i, 0 < p i)
    (ha : ∀ f ω, Load p (A f ω) k) (hb : ∀ f ω, Load p (B f ω) k)
    (degree : ∀ v, ((univ.filter (fun f => a f = v)).card:ℝ) ≤ S) (u : P × I → ℝ) :
    ∑ f, avg (fun ω => sqLen (fun j => centered
      (fun r => block p (A f r) (B f r) (a f) (b f)) ω u (basis j))) ≤ S*k^2*sqLen u := by
  have term (f : F) :
      avg (fun ω => sqLen (fun j => centered
        (fun r => block p (A f r) (B f r) (a f) (b f)) ω u (basis j))) ≤ k^2*sqLen (row u (a f)) :=
    (centerAction _ u).trans ((mono (fun ω =>
      blockAction pos (ha f ω) (hb f ω) (a f) (b f) u)).trans_eq (constAvg _))
  apply (sum_le_sum (fun f _ => term f)).trans
  rw [←sum_fiberwise univ a (fun f => k^2*sqLen (row u (a f))),rowSum u,mul_sum]
  apply sum_le_sum
  intro v _
  have e := sum_congr (s₁:=univ.filter (fun f => a f = v)) (s₂:=univ.filter (fun f => a f = v))
    (f:=fun f => k^2*sqLen (row u (a f))) (g:=fun _ => k^2*sqLen (row u v))
    rfl (fun f hf => by rw [(mem_filter.mp hf).2])
  rw [e,sum_const,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (degree v) (mul_nonneg (sq_nonneg k) (nn _))
#print axioms variance
end BitScale.Sampling
