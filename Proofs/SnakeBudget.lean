import SnakeInstance
import SiteCount
namespace BitScale.Snake
open Projected Projected.Array Sampling
variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}
abbrev Rows (d : ℕ) := RowTag (Fin d)
abbrev Cells (d : ℕ) := CellTag (Fin d)
theorem totals (d : ℕ) :
    Fintype.card (Rows d)+Fintype.card (Cells d) = 46+32*d := by
  simp [Rows,Cells,RowTag,CellTag,Fintype.card_prod];ring
theorem tagBound (d : ℕ) (pd : 1 ≤ d) :
    (Fintype.card (Rows d):ℝ)+Fintype.card (Cells d) ≤ 78*d := by
  exact_mod_cast (show Fintype.card (Rows d)+Fintype.card (Cells d) ≤ 78*d by rw [totals];omega)
theorem labelBound (Z : H → Prop) [Fintype {z // Z z}] [Fintype {y : Fin d → H // ∀ i, Z (y i)}] :
    (Fintype.card (Label (Rows (d+1)) (Cells (d+1)) H (Fin d → H)
       {z // Z z} {y : Fin d → H // ∀ i, Z (y i)}):ℝ) ≤
      ((Fintype.card (Rows (d+1)):ℝ)+Fintype.card (Cells (d+1)))*(Fintype.card H:ℝ)^(2*(d+1)) := by
  have a := Fintype.card_le_of_injective (Subtype.val : {z // Z z} → H) Subtype.val_injective
  have b := Fintype.card_le_of_injective (Subtype.val : {y : Fin d → H // ∀ i, Z (y i)} → (Fin d → H)) Subtype.val_injective
  have c := Nat.mul_le_mul a b
  have e : 1 ≤ Fintype.card H * Fintype.card (Fin d → H) := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  let m := Fintype.card H * Fintype.card (Fin d → H)
  have h : m = Fintype.card H^(d+1) := by simp [m,pow_succ,mul_comm]
  rw [mul_comm 2,pow_mul]
  norm_cast
  rw [←h,add_mul]
  unfold Label
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (by rw [pow_two];exact Nat.le_mul_of_pos_right _ e)
  · rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c)
#print axioms labelBound
end BitScale.Snake
