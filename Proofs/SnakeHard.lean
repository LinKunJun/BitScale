import FractionEnvelope
import SnakeBudget
namespace BitScale.Snake
open Projected Projected.Array Sampling Interpolation Real
open scoped Classical
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2048
variable {H : Type} [AddCommGroup H] [Fintype H] {P N d k t : ℕ} {δ : ℝ}
noncomputable def layers (d : ℕ) (δ : ℝ) :=
  ⌊4/((epsilon (Rows d) (Cells d) d)^2*δ)⌋₊+1
theorem snakeHard (bern : MatrixInput) (key : H → Fin P) (inj : Function.Injective key)
    (flag : H → Bool) (Z : H → Prop) [Nonempty {x // Z x}]
    (hp : 64 ≤ P) (hn : 64 ≤ N) (ord : paired key flag P (id : H → H))
    (trans : ∀ u : H, paired key flag N (fun x : {x // Z x} => u+x.val))
    (rig : Rigid Z (2*(k+1))) (mot : TransitiveSteps Z)
    (hk : 0 < k) (lay : k+1 = layers (d+1) δ)
    (hd : 0 < δ) (hu : δ < 1) (pb : 0 < t)
    (exponent : t*(8^(d+1))^2 ≤ Fintype.card H^(d+1) * (Fintype.card {x // Z x}^(d+1)-8^(d+1))) :
    ∃ n : ℕ, Barrier n t δ ∧ log n ≤ (((d+1:ℕ):ℝ)+6)*log (Fintype.card H) +
        (20*overhead δ)*(d+1:ℕ) := by
  classical
  have ri : Rigid Z 2 := fun _ _ _ _ h => rig _ _ _ _ (h.trans (by omega))
  let T := array key flag Z ri d
  obtain ⟨W⟩ := wires key flag Z ri inj d
  have top : ∀ a j, 1 < T.finalRank a j false := by
    intros;change (1:ℤ) < 2*↑(P^(d+1))+6;omega
  let p := smallPacket T W 0 Z top (aligned key flag Z ri)
  have he : p.Heavy (d+1) t := instanceHeavy key flag Z ri hp hn ord trans W top t pb exponent
  have count := codeSize T d (Fintype.card_fin _) (by simp) (by simp)
  have move : TransitiveSteps T.projected := productTransitive mot
  have r : Rigid T.projected (2*(k+1)) := product rig _
  letI : Nonempty {y // T.projected y} := by
    obtain ⟨x,a⟩ := (inferInstance : Nonempty {x // Z x})
    exact ⟨⟨fun _ => x,fun _ => a⟩⟩
  letI : Nonempty (Rows (d+1)) := ⟨.inl false⟩
  letI : Nonempty (Cells (d+1)) := ⟨.inl (0,false,false)⟩
  refine fromPacket (P:=Fintype.card H) (k:=k) (d:=d+1) (b:=t) (Y:=T.projected) bern p r move he hd hu hk (by omega) Fintype.card_pos lay (tagBound _ (by omega)) ?_ ?_ count
  · exact @labelBound H _ _ d Z (inferInstance : Fintype {z // Z z}) (inferInstance : Fintype {y // T.projected y})
  · have c := Fintype.card_le_of_injective (Subtype.val : {z // Z z} → H) Subtype.val_injective
    unfold loadFactor
    rw [mul_assoc,pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr c) (by positivity)) (by positivity)
#print axioms snakeHard
end BitScale.Snake
