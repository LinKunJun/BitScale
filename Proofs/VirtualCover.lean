import Virtual

namespace Boundary
open KleinSwap BitScale Finset
variable {V R : Type} [Fintype V] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem sourceCover (G : V → V → Prop) (src : ℕ → V) (n : ℕ)
    (rank : V → ℕ) (top : ∀ u v, G u v → rank u < rank v)
    (allSrc : ∀ x, (∀ y, ¬G y x) → ∃ i ≤ n, src i = x) :
    ∀ v, ∃ a ≤ n, ∃ p, Walk G (src a) v p := by
  classical
  intro v
  let pred := univ.filter fun x => ∃ p, Walk G x v p
  have ne : pred.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,[],.nil _⟩⟩
  obtain ⟨s,mem,best⟩ := exists_min_image pred rank ne
  obtain ⟨p,hp⟩ := (mem_filter.mp mem).2
  have source (u : V) (e : G u s) : False :=
    (not_lt.mpr (best u (mem_filter.mpr ⟨mem_univ _,_,.step e hp⟩))) (top u s e)
  obtain ⟨i,hi,rfl⟩ := allSrc s source
  exact ⟨i,hi,p,hp⟩

theorem virtualSources (G : V → V → Prop) (w : Edge V → R) (src : ℕ → V) (n : ℕ)
    (rank : V → ℕ) (top : ∀ u v, G u v → rank u < rank v)
    (allSrc : ∀ x, (∀ y, ¬G y x) → ∃ i ≤ n, src i = x) :
    ∃ (H : R) (d : ℕ → V → R), 0 < H ∧
      (∀ i ≤ n, ∀ v, ∃ a ≤ n, ∃ p, Walk G (src a) v p ∧ d i v = toll H i a + cost w p) ∧
      (∀ i ≤ n, ∀ a ≤ n, ∀ v p, Walk G (src a) v p → d i v ≤ toll H i a + cost w p) ∧
      (∀ i ≤ n, Admissible G w (d i)) ∧
      (∀ i ≤ n, ∀ v p, Optimal G w (src i) v p → Tight w (d i) p) :=
  virtualDistances G w src n rank top (sourceCover G src n rank top allSrc)

#print axioms sourceCover
#print axioms virtualSources
end Boundary
