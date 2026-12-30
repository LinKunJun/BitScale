import SamplingUniform
namespace BitScale.Sampling
open Finset Real
variable {R I P J F Ω : Type} [Fintype R] [Fintype I] [Fintype P]
    [Fintype J] [Fintype F] [Fintype Ω] [DecidableEq F] [DecidableEq I] [DecidableEq P]
    [Nonempty Ω] [Nonempty R] [Nonempty F] [Nonempty J] [Nonempty I]

def LabelPairs (p : I → ℝ) (A : R → F → Ω → J → I) :=
  ∀ x y, x ≠ y → ∀ f j i l, ((univ.filter (fun ω => A x f ω j = i ∧ A y f ω j = l)).card:ℝ) =
    (Fintype.card Ω:ℝ) * p i * p l

theorem pairLaw {p : I → ℝ} {A : R → F → Ω → J → I} (pairs : LabelPairs p A) :
    Law p A := by
  intro x y ne f j g h
  let index := fun ω => (A x f ω j,A y f ω j)
  let T := fun ω => g (A x f ω j) * h (A y f ω j)
  have z (i l : I) : (∑ ω ∈ univ.filter (fun ω => index ω = (i,l)), T ω) =
      (Fintype.card Ω : ℝ) * (p i * g i) * (p l*h l) := by
    have constant : ∀ ω ∈ univ.filter (fun ω => index ω = (i,l)), T ω = g i*h l := by
      intro ω hw
      obtain ⟨u,v⟩ := Prod.mk.inj (mem_filter.mp hw).2
      unfold T;rw [u,v]
    rw [sum_congr rfl constant,sum_const,nsmul_eq_mul]
    simp only [index,Prod.mk.injEq,pairs x y ne f j i l]
    ring
  change (∑ ω, T ω)/(Fintype.card Ω:ℝ) = _
  rw [← sum_fiberwise univ index T,Fintype.sum_prod_type]
  simp_rw [z]
  simp only [← mul_sum,←sum_mul,mean]
  field_simp [ne_of_gt (poscard Ω)]
  <;> ring

theorem roleLoad {p : I → ℝ} (A : J → I) (d : ℕ) (P q roles : ℝ)
    (pp : 0 < P) (pq : 1 ≤ q) (pr : 0 < roles)
    (tracks : (Fintype.card J:ℝ) = P^d*q^d)
    (kind : ∀ i,
      (p i = 1/(roles*P^(d+1)) ∧ ((univ.filter (fun j => A j = i)).card:ℝ) ≤ q^d) ∨
      (p i = 1/(roles*P^(d+1)*q^(d+1)) ∧ (univ.filter (fun j => A j = i)).card ≤ 1)) :
    Load p A (roles*P*q*Fintype.card J) := by
  intro i
  have qp : 0 < q := zero_lt_one.trans_le pq
  rcases kind i with ⟨e,h⟩|⟨e,h⟩
  · rw [tracks,e]
    apply h.trans
    rw [pow_succ]
    field_simp
    <;> nlinarith
  · rw [tracks,e,pow_succ,pow_succ]
    apply (show ((univ.filter (fun j => A j = i)).card:ℝ) ≤ 1 by exact_mod_cast h).trans
    field_simp
    <;> nlinarith

theorem layerCount (η δ : ℝ) (hp : 0 < η) (hd : 0 < δ)
    (layers : Fintype.card R = ⌊4/(η^2*δ)⌋₊ + 1) :
    4 < (Fintype.card R:ℝ)*η^2*δ := by
  rw [layers,Nat.cast_add,Nat.cast_one,mul_assoc]
  exact (div_lt_iff₀ (by positivity : 0 < η^2*δ)).mp (Nat.lt_floor_add_one _)

theorem sampling [DecidableEq R] (bern : Tropp F Ω (P × I))
    (p : I → ℝ) (A : R → F → Ω → J → I) (a : R → F → P)
    (η δ S W : ℝ) (hp : 0 < η) (hd : 0 < δ) (hs : 0 < S) (hw : 0 < W)
    (small : η^2*δ/8 ≤ W)
    (layers : Fintype.card R = ⌊4/(η^2*δ)⌋₊ + 1)
    (hS : 16*(W/(η^2*δ/8))^2 * log (8*(Fintype.card R:ℝ)^3*S*Fintype.card I) ≤ S)
    (dim : (Fintype.card P:ℝ) = 2*Fintype.card R*S)
    (lines : (Fintype.card F:ℝ) = Fintype.card R*S^2)
    (unit : ∑ i, p i = 1) (pos : ∀ i, 0 < p i)
    (pairs : LabelPairs p A)
    (load : ∀ x f ω, Load p (A x f ω) (W*Fintype.card J))
    (degree : ∀ x v, ((univ.filter (fun f => a x f = v)).card:ℝ) ≤ S) :
    ∃ σ : F → Ω, ∀ bad : R → P → I → Bool,
      (∀ x v, η ≤ ∑ i ∈ univ.filter (fun i => bad x v i = true), p i) →
      ∀ good : Finset (F × J),
       (∀ z ∈ good, ∀ x, bad x (a x z.1) (A x z.1 (σ z.1) z.2) = false) →
       (good.card:ℝ) < δ * Fintype.card (F × J) := by
  obtain ⟨σ,ok⟩ := commonTable bern p A a S W (η^2*δ/8) hs hw (by positivity)
    small hS dim pos load degree
  refine ⟨σ,?_⟩
  intro bad heavy good survived
  let g := fun x v i => if bad x v i then (1:ℝ) else 0
  exact uniformEstimate unit pos (pairLaw pairs) hs hp hd dim lines rfl
    (layerCount η δ hp hd layers) ok g
    (by intro x v i; unfold g; split <;> norm_num)
    (by intro x v; simpa [mean,g,mul_ite,sum_filter] using heavy x v) good
    (by intro z hz x; simp [g,survived z hz x])
#print axioms sampling
end BitScale.Sampling
