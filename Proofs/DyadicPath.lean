import Dyadic
import FractionPath
import Survive
namespace BitScale.Survive
open Finset Fraction
theorem lemmaD1 (ar : Cayley) :
    ∃ C : ℕ, ∀ k : ℕ, 0 < k → ∃ D : Finset ℕ,
      D.card ≤ C * (k.log2+2)^2 ∧ (∀ i ∈ D, 0 < i) ∧
      ∀ S : Finset ℕ, 48*S.card ≤ k →
        ∃ l : List ℕ, l.Nodup ∧ (∀ a ∈ l, a < k ∧ a ∉ S) ∧
          l.IsChain (fun x y => x < y ∧ y-x ∈ D) ∧ k ≤ 2*l.length ∧
          k ≤ l.length + 16*S.card := by
  obtain ⟨C,e⟩ := sparseExpansion ar
  refine ⟨C,fun k p => ?_⟩
  obtain ⟨D,sz,good,exp⟩ := e k
  refine ⟨D,sz,good,fun S few => ?_⟩
  obtain ⟨x,y,m,large,more,path⟩ := survive exp p few
  obtain ⟨l,_,_,chain,ok,rfl⟩ := path.toList
  have strict : l.IsChain (· < ·) := chain.imp fun {_ _} a => a.1
  exact ⟨l,List.nodup_iff_pairwise_ne.mpr
    ((List.isChain_iff_pairwise.mp strict).imp fun {_ _} h => ne_of_lt h),ok,chain,large,more⟩
#print axioms lemmaD1
end BitScale.Survive
