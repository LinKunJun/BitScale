import Fraction
namespace BitScale.Survive
open Finset
def Local (k : ℕ) (G : ℕ → ℕ → Prop) : Prop :=
  ∀ a t g : ℕ, 0 < t → g ≤ 1 → a+2*t+g ≤ k →
  ∀ S T : Finset ℕ, S ⊆ Ico a (a+t) → T ⊆ Ico (a+t+g) (a+2*t+g) →
  t ≤ 4*S.card → t ≤ 4*T.card → ∃ x ∈ S, ∃ y ∈ T, G x y
end BitScale.Survive
