import NearJoint
import NearThreshold
namespace BitScale
open KleinSwap Sampling Real Filter Finset
def Needs (n : ℕ) (δ bound : ℝ) :=
  ∃ (U J : Type) (_ : Fintype U) (_ : Fintype J), Fintype.card U ≤ n ∧
    ∃ (G : U → U → Prop) (W : Edge U → ℤ) (q : J → Request U),
      (∀ a b, G a b → 0 < W (a,b)) ∧
      (∀ z, Wins G W (q z)) ∧ Function.Injective (fun z => ((q z).s,(q z).t)) ∧
      (∀ z, (q z).s ≠ (q z).t) ∧
      ∀ w bits, Fits G w bits → ∀ good : Finset J, (∀ z ∈ good, Wins G w (q z)) →
        δ*Fintype.card J ≤ (good.card:ℝ) → bound ≤ bits

theorem barrierNeeds {n t : ℕ} {δ a : ℝ} (h : Barrier n t δ) (l : a ≤ t) : Needs n δ a := by
  obtain ⟨U,J,f,g,c,G,W,q,p,v,i,r,h⟩ := h
  refine ⟨U,J,f,g,c,G,W,q,p,v,i,r,?_⟩
  intro w bits fit good yes size
  apply l.trans
  apply Nat.cast_le.mpr
  by_contra! e
  have ft : Fits G w t := fun x y m => ⟨(fit x y m).1,
    (fit x y m).2.trans_le (pow_le_pow_right₀ (by norm_num) e.le)⟩
  exact (not_lt_of_ge size) (h w ft good yes)

theorem nearNeeds (ar : Survive.Cayley) {δ : ℝ} (h : 1-1/(76*48^2) ≤ δ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, Needs n δ ((n:ℝ)^2 * exp (-C*√(log n))) := by
  classical
  obtain ⟨c,N,t⟩ := Digits.nearAll ar
  refine ⟨c,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨b,D,card,inj,_,hard⟩ := t n hn
  let q : Digits.Tag b → Request (Digits.V b D) := fun t =>
    ⟨Digits.source t,Digits.terminal t,Digits.requests (Digits.concreteArray b D) t⟩
  refine ⟨Digits.V b D,Digits.Tag b,inferInstance,inferInstance,card,Digits.actualGraph b D,Digits.price,q,
    (Digits.joint b D).1,(Digits.joint b D).2,inj,Digits.noLoops,?_⟩
  intro w bits fit good win size
  refine hard w (univ \ good) bits ?_ (Digits.nearThreshold good δ h size) fit
  intro t ht
  exact win t (by by_contra m;exact ht (mem_sdiff.mpr ⟨mem_univ _,m⟩))

/-- BitScale, arXiv Theorem 4.1. Isolated vertices may be added to reach n.
MatrixInput and Cayley are the external matrix concentration and expansion
inputs documented in SamplingBernstein and Dyadic. -/
theorem theorem41 (bern : MatrixInput) (ar : Survive.Cayley) (δ : ℝ) (hd : 0 < δ) (hu : δ < 1) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Needs n δ ((n:ℝ)^2 * exp (-C*log n/√(log (log n))))) ∧
    (1-1/(76*48^2) ≤ δ → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, Needs n δ ((n:ℝ)^2 * exp (-C*√(log n)))) ∧
    (∀ (n : ℕ) (G : Fin n → Fin n → Prop) (w : Edge (Fin n) → ℝ),
       (∀ u v, G u v → 0 < w (u,v)) → ∃ W, Fits G W (3*(n*n)+2) ∧
        ∀ s t q, Optimal G w s t q ↔ Optimal G W s t q) := by
  refine ⟨?_,nearNeeds ar,fun _ => allPairsUpper⟩
  obtain ⟨c,p,h⟩ := Snake.generalFraction bern hd hu
  refine ⟨c,p,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨t,u,v⟩ := hn
  exact barrierNeeds u v
#print axioms theorem41
end BitScale
