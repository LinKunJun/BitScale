import BitThreshold
import KleinWindows

namespace BitScale
open KleinSwap Padding

/-- Corollary 1.2: even if the new winners need only be included in the old
winners, quadratic bits are necessary on some three-layer inputs. -/
theorem inclusionLower (n : ℕ) (hn : 256 ≤ n) :
    ∃ (G : Fin n → Fin n → Prop) (w : Edge (Fin n) → ℝ),
      ThreeLayers G ∧ (∀ x y, G x y → 0 < w (x,y)) ∧
      (∀ s t p, Optimal G w s t p → Unique G w s t p) ∧
      ∀ (z : Edge (Fin n) → ℤ) bits, Fits G z bits →
        (∀ s t p, Optimal G z s t p → Optimal G w s t p) →
        n*n ≤ 65536*bits := by
  obtain ⟨G,tiers,I,inst,root,H,_,⟨w,pos,valid⟩,lb⟩ :=
    exactStrict n n hn (by omega) le_rfl
  obtain ⟨w',pw,keep⟩ := breakTies pos
  refine ⟨G,w',tiers,pw,fun s t p h => (keep s t p h).2,?_⟩
  intro z bits fit incl
  apply lb z bits fit
  intro i v t h
  let p := Two (root i) v t
  have old : Unique G w (root i) t p := valid i v t h
  have claim (q) (oq : Optimal G z (root i) t q) : p = q :=
    (uniqueByOpt.mp old).2 _ (keep _ _ _ (incl _ _ _ oq)).1
  have positive : ∀ x y, G x y → 0 < z (x,y) := by
    intro x y e
    have b := (fit x y e).1
    omega
  obtain ⟨q,oq⟩ := existsOptimal (List.finRange n) List.mem_finRange positive old.1
  change Unique G z (root i) t p
  exact uniqueByOpt.mpr ⟨by rw [claim q oq];exact oq,claim⟩

#print axioms inclusionLower
end BitScale
