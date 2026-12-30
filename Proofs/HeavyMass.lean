import SamplingInterface
import FractionVary

namespace BitScale.Heavy
open KleinSwap Sampling Finset
variable {R D B X C Y I S V : Type}

def reindex (row : R → (B × X) ≃ I) (cell : D → (B × X) ≃ I)
    (step : D → (C × Y) ≃ S) :
    Sampling.Label R D B X C Y ≃ Fraction.Label R D I S :=
  Equiv.sumCongr (Equiv.prodCongrRight row)
    (Equiv.prodCongrRight fun d => Equiv.prodCongr (cell d) (step d))

variable [Fintype R] [Fintype D] [Fintype B] [Fintype X] [Fintype C] [Fintype Y]
  [Fintype I] [Fintype S]

noncomputable def localMass : Fraction.Label R D I S → ℝ
  | .inl _ => 1 / (((Fintype.card R:ℝ)+Fintype.card D)*Fintype.card I)
  | .inr _ => 1 / (((Fintype.card R:ℝ)+Fintype.card D)*Fintype.card I*Fintype.card S)

theorem transfer (row : R → (B × X) ≃ I) (cell : D → (B × X) ≃ I)
    (step : D → (C × Y) ≃ S) (bad : Fraction.Label R D I S → Bool) :
    ∑ i ∈ univ.filter (fun i => bad (reindex row cell step i) = true), probabilityMass i =
    ∑ i ∈ univ.filter (fun i => bad i = true), localMass i := by
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv (reindex row cell step)
  intro i
  have eq : probabilityMass i = localMass (reindex row cell step i) := by
    rcases i with ⟨r,u⟩|⟨d,u,v⟩
    · change 1 / (((Fintype.card R:ℝ)+Fintype.card D)*Fintype.card B*Fintype.card X) =
        1 / (((Fintype.card R:ℝ)+Fintype.card D)*Fintype.card I)
      rw [←Fintype.card_congr (row r),Fintype.card_prod,Nat.cast_mul,mul_assoc]
    · change 1 / (((Fintype.card R:ℝ)+Fintype.card D)*Fintype.card B*Fintype.card X*Fintype.card C*Fintype.card Y) =
        1 / (((Fintype.card R:ℝ)+Fintype.card D)*Fintype.card I*Fintype.card S)
      rw [←Fintype.card_congr (cell d),←Fintype.card_congr (step d)]
      simp only [Fintype.card_prod,Nat.cast_mul,mul_assoc]
  rw [eq]

variable {graph : V → V → Prop} {w : Edge V → ℤ}
theorem rowGood (r : Fraction.Label R D I S → Request V) (i : I)
    (hi : i ∉ Fraction.missRows (failureFlags graph w r)) :
    ∀ a, Wins graph w (r (.inl (a,i))) := by
  intro a
  by_contra bad
  exact hi (mem_filter.mpr ⟨mem_univ _,a,by simp [failureFlags,bad]⟩)

theorem cellGood (r : Fraction.Label R D I S → Request V) (i : I) (j : S)
    (hj : j ∉ Fraction.missCells (failureFlags graph w r) i) :
    ∀ a, Wins graph w (r (.inr (a,i,j))) := by
  intro a
  by_contra bad
  exact hj (mem_filter.mpr ⟨mem_univ _,a,by simp [failureFlags,bad]⟩)

variable [AddCommGroup X] {Yp : X → Prop} [Fintype {y // Yp y}] {U : Type}
theorem liftPacket (P : Packet R D B C X U Yp)
    (row : R → (B × X) ≃ I) (cell : D → (B × X) ≃ I)
    (step : D → (C × {y // Yp y}) ≃ S)
    (graph : V → V → Prop) (r : Fraction.Label R D I S → Request V)
    (pull : (Edge U → ℤ) → Edge V → ℤ)
    (d b : ℕ)
    (price : ∀ z, Fits P.G z b → Fits graph (pull z) b)
    (win : ∀ z t x y, Wins P.G z (P.segment t x y) →
      Wins graph (pull z) (r (reindex row cell step (select t x y))))
    (mass : ∀ w, Fits graph w b →
      epsilon R D d ≤ ∑ i ∈ univ.filter (fun i => failureFlags graph w r i = true), localMass i) :
    P.Heavy d b := by
  intro z fit
  let bad := failureFlags graph (pull z) r
  refine ⟨fun i => bad (reindex row cell step i),?_,?_⟩
  · rw [transfer row cell step bad]
    exact mass _ (price z fit)
  · intro t x y ok
    simp [bad,failureFlags,win z t x y ok]
#print axioms liftPacket
end BitScale.Heavy
