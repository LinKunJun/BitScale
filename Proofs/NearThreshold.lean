import NearAll
import FractionAll
namespace BitScale.Digits
open Finset Real
theorem nearThreshold {I : Type} [Fintype I] [DecidableEq I] (good : Finset I) (δ : ℝ)
    (h : 1-1/(76*48^2) ≤ δ) (won : δ*Fintype.card I ≤ (good.card:ℝ)) :
    76*48^2*(univ \ good).card ≤ Fintype.card I := by
  have v := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))
  have t : 76*48^2*Fintype.card I ≤ Fintype.card I + 76*48^2*good.card := by
    exact_mod_cast (by linarith only [v,won] :
      (76:ℝ)*48^2*Fintype.card I ≤ Fintype.card I + 76*48^2*good.card)
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  norm_num at t ⊢;omega

theorem noLoops {b : ℕ} {D : Finset ℕ} (t : Tag b) :
    source (D:=D) t ≠ terminal (D:=D) t := by
  rcases t with ⟨i,j,r|r⟩ <;> simp [source,start,terminal,pre,inner,rowEnd,cellEnd]
#print axioms nearThreshold
end BitScale.Digits
