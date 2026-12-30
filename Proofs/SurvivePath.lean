import FractionPath
import Survive
namespace BitScale.Survive
open Finset Fraction

theorem localPath {k : ℕ} {G : ℕ → ℕ → Prop}
    (exp : Local k G) (forward : ∀ x y, G x y → x < y) (D : Finset ℕ)
    (few : 48*D.card ≤ k) :
    ∃ l : List ℕ, l.Nodup ∧ l.IsChain G ∧ (∀ i ∈ l, i < k ∧ i ∉ D) ∧
      k ≤ 2*l.length ∧ k ≤ l.length + 16*D.card := by
  by_cases h : 0 < k
  · obtain ⟨x,y,n,le,strong,path⟩ := survive exp h few
    obtain ⟨l,_,_,chain,legal,rfl⟩ := path.toList
    have ord : l.IsChain (fun a b => a < b) := chain.imp (fun {a b} => forward a b)
    exact ⟨l,List.nodup_iff_pairwise_ne.mpr (ord.pairwise.imp (fun {_ _} g => g.ne)),
      chain,legal,le,strong⟩
  · exact ⟨[],by simp [show k = 0 by omega]⟩
#print axioms localPath
end BitScale.Survive
