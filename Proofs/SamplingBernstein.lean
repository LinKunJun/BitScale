import SamplingIncidence

namespace BitScale.Sampling
open Finset Real
open scoped Classical

variable {F Ω X : Type} [Fintype F] [Fintype Ω] [Fintype X]
    [DecidableEq F] [DecidableEq X]

noncomputable def failure (A : F → Ω → Op X) (t : ℝ) :=
  univ.filter (fun σ : F → Ω => ∃ u v : X → ℝ,
    t*√(sqLen u)*√(sqLen v) < |∑ f, A f (σ f) u v|)

/-- Finite, uniformly distributed square rectangular specialization of
Joel A. Tropp (2012), User-friendly tail bounds for sums of random matrices,
Theorem 1.6, DOI 10.1007/s10208-011-9099-z. The two variance tests are
the quadratic forms of E[X Xᵀ] and E[Xᵀ X]. Each independent draw is a
coordinate in the uniform product F → Ω. The tail uses strict inequality.
This is an explicit hypothesis, not a new global axiom. -/
def Tropp (F Ω X : Type) [Fintype F] [Fintype Ω] [Fintype X] [DecidableEq F]
    [DecidableEq X] : Prop :=
  ∀ (A : F → Ω → Op X) (v k t : ℝ), 0 < v → 0 < k → 0 < t →
  (∀ f ω, Bi (A f ω)) →
  (∀ f u w, avg (fun ω => A f ω u w) = 0) →
  (∀ f ω, Bounded (A f ω) k) →
  (∀ u, ∑ f, avg (fun ω => sqLen (fun i => A f ω u (basis i))) ≤ v*sqLen u) →
  (∀ u, ∑ f, avg (fun ω => sqLen (fun i => A f ω (basis i) u)) ≤ v*sqLen u) →
  ((failure A t).card:ℝ) ≤ Fintype.card (F → Ω) *
    (2*Fintype.card X * exp (-(t^2/(2*(v+k*t/3)))))

theorem centerZero [Nonempty Ω] (B : Ω → Op X) (u v : X → ℝ) :
    avg (fun ω => centered B ω u v) = 0 := by
  unfold centered avg
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (poscard Ω).ne',
    sub_self,zero_div]

variable {P I J : Type} [Fintype P] [Fintype I] [Fintype J] [DecidableEq P] [DecidableEq I]
noncomputable def matrices (p : I → ℝ) (A B : F → Ω → J → I) (a b : F → P) :
    F → Ω → Op (P × I) := fun f => centered
        (fun ω => block p (A f ω) (B f ω) (a f) (b f))

theorem transposeMatrices (p : I → ℝ) (A B : F → Ω → J → I) (a b : F → P)
    (f : F) (ω : Ω) (u v : P × I → ℝ) :
    matrices p A B a b f ω u v = matrices p B A b a f ω v u := by
  unfold matrices centered
  dsimp only
  rw [transpose]
  congr 1
  exact congrArg avg (funext fun r => transpose _ _ _ _ _ _ _)

theorem onePair [Nonempty Ω] (bern : Tropp F Ω (P × I))
    (p : I → ℝ) (A B : F → Ω → J → I) (a b : F → P) (S k t : ℝ)
    (hs : 0 < S) (hk : 0 < k) (ht : 0 < t) (pos : ∀ i, 0 < p i)
    (ha : ∀ f ω, Load p (A f ω) k) (hb : ∀ f ω, Load p (B f ω) k)
    (da : ∀ v, ((univ.filter (fun f => a f = v)).card:ℝ) ≤ S)
    (db : ∀ v, ((univ.filter (fun f => b f = v)).card:ℝ) ≤ S) :
    ((failure (matrices p A B a b) t).card:ℝ) ≤ Fintype.card (F → Ω) *
      (2*Fintype.card (P × I) * exp (-(t^2/(2*(S*k^2+2*k*t/3))))) := by
  apply bern _ (S*k^2) (2*k) t (by positivity) (by positivity) ht
  · exact fun f ω => centerBi (fun _ => blockBi _ _ _ _ _) ω
  · exact fun f u v => centerZero _ _ _
  · intro f ω
    exact centerBound (fun r => blockBound pos (ha f r) (hb f r) _ _) ω
  · exact variance _ _ _ _ _ _ _ pos ha hb da
  · intro u
    simp_rw [transposeMatrices p A B a b]
    exact variance _ _ _ _ _ _ _ pos hb ha db u

variable {R : Type} [Fintype R] [DecidableEq R]

def TableBound (p : I → ℝ) (A : R → F → Ω → J → I) (a : R → F → P)
    (t : ℝ) (σ : F → Ω) :=
  ∀ x y, x ≠ y → ∀ u v, |∑ f, matrices p (A x) (A y) (a x) (a y) f (σ f) u v| ≤
      t * √(sqLen u) * √(sqLen v)

theorem commonTable [Nonempty Ω] [Nonempty R] [Nonempty J] [Nonempty I]
    (bern : Tropp F Ω (P × I)) (p : I → ℝ)
    (A : R → F → Ω → J → I) (a : R → F → P) (S W τ : ℝ)
    (hs : 0 < S) (hw : 0 < W) (ht : 0 < τ) (small : τ ≤ W)
    (hS : 16*(W/τ)^2 * log (8*(Fintype.card R:ℝ)^3*S*Fintype.card I) ≤ S)
    (dim : (Fintype.card P:ℝ) = 2*Fintype.card R*S)
    (pos : ∀ i, 0 < p i)
    (load : ∀ x f ω, Load p (A x f ω) (W*Fintype.card J))
    (degree : ∀ x v, ((univ.filter (fun f => a x f = v)).card:ℝ) ≤ S) :
    ∃ σ, TableBound p A a (τ*S*Fintype.card J/2) σ := by
  let t := τ*S*Fintype.card J/2
  let k := W*Fintype.card J
  let ev := fun z : R × R => failure (matrices p (A z.1) (A z.2) (a z.1) (a z.2)) t
  let prob := 2*Fintype.card (P × I) * exp (-(t^2/(2*(S*k^2+2*k*t/3))))
  let N := (Fintype.card (F → Ω):ℝ)
  have j := poscard J
  have pk : 0 < k := mul_pos hw j
  have pt : 0 < t := by unfold t; positivity
  have probBound : (Fintype.card R:ℝ)^2 * prob < 1 := by
    unfold prob t k
    rw [Fintype.card_prod,Nat.cast_mul,dim]
    simpa only [mul_assoc] using probability _ _ _ _ _ _ (poscard R) hs hw j (poscard I) ht small hS
  have bound (z : R × R) : ((ev z).card:ℝ) ≤ N*prob :=
    onePair bern _ _ _ _ _ S k t hs pk pt pos (load z.1) (load z.2) (degree z.1) (degree z.2)
  have union : ((univ.biUnion ev).card:ℝ) ≤ ∑ z, ((ev z).card:ℝ) := by
    exact_mod_cast card_biUnion_le (s:=univ) (t:=ev)
  have h := union.trans (sum_le_sum fun z _ => bound z)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul] at h
  have less : ((univ.biUnion ev).card:ℝ) < N := by
    have pn : 0 < N := poscard _
    linarith only [h,mul_lt_mul_of_pos_left probBound pn]
  have ex : ∃ σ : F → Ω, σ ∉ univ.biUnion ev := by
    by_contra! bad
    have all : (univ : Finset (F → Ω)) ⊆ univ.biUnion ev := fun σ _ => bad σ
    have gt := card_le_card all
    rw [card_univ] at gt
    exact (not_le.mpr less) (by unfold N;exact_mod_cast gt)
  obtain ⟨σ,good⟩ := ex
  refine ⟨σ,fun x y _ u v => le_of_not_gt fun e => good ?_⟩
  exact mem_biUnion.mpr ⟨(x,y),mem_univ _,mem_filter.mpr ⟨mem_univ _,u,v,e⟩⟩
#print axioms commonTable
end BitScale.Sampling
