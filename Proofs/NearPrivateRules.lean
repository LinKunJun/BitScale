import NearSinkRules
namespace BitScale.Digits
open Fraction KleinSwap
variable {b : ℕ}
theorem rowSinkRule (i : Idx b) (a : Point b) (d : Fin 7) (r : Fin 6)
    (pos : 0 < charge a (.rowSink i d))
    (all : ∀ u : Fin 6, rowValue b u d ≤ phi (outsideM u) a + charge a (.rowSink i d))
    (non : ∀ j u, 0 ≤ phi (some j,u) a)
    (hit : rowValue b r d = phi (outsideM r) a + charge a (.rowSink i d)) :
    Exact (outsideM r) a (.rowSink i d) := by
  refine ⟨⟨pos,?_⟩,?_⟩
  · rintro ⟨_|j,u⟩ _ _
    · exact ⟨trivial,by simpa only [phi,raw,↓reduceIte,outsideM] using all u⟩
    · refine ⟨trivial,?_⟩
      have z := add_nonneg (non j u) pos.le
      simpa [phi,raw] using z
  · simpa only [phi,raw,outsideM,↓reduceIte] using hit
end BitScale.Digits
