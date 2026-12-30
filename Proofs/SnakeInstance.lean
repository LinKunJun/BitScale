import ArraySupport
namespace BitScale.Snake
open Fraction Projected Projected.Array Sampling
open scoped Classical
variable {H : Type} [AddCommGroup H] [Fintype H] {P N d : ℕ}
variable (key : H → Fin P) (flag : H → Bool) (Z : H → Prop) (rig : Rigid Z 2)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
theorem instanceHeavy (hp : 64 ≤ P) (hn : 64 ≤ N) (ord : paired key flag P (id : H → H))
    [Nonempty {x // Z x}] (trans : ∀ u : H, paired key flag N (fun x : {x // Z x} => u+x.val))
    (W : Wires (array key flag Z rig d)) (top : ∀ a j, 1 < (array key flag Z rig d).finalRank a j false)
    (b : ℕ) (pb : 0 < b)
    (exponent : b*(8^(d+1))^2 ≤ Fintype.card H^(d+1) * (Fintype.card {x // Z x}^(d+1)-8^(d+1))) :
    (smallPacket (array key flag Z rig d) W 0 Z top (aligned key flag Z rig)).Heavy (d+1) b := by
  classical
  let T := array key flag Z rig d
  let eq : Shift T ≃ (Fin (d+1) → {x // Z x}) := Equiv.subtypePiEquivPi (p:=fun _ => Z)
  letI : Nonempty (Shift T) := ⟨eq.symm (fun _ => Classical.choice inferInstance)⟩
  obtain ⟨E,fe,ne,R,s,r⟩ := rowLines key flag Z rig hp ord d
  letI : NeZero (width N ^ (d+1)) := ⟨(pow_pos (by unfold width;omega : 0 < width N) _).ne'⟩
  choose Q q adj using cellLines (d:=d) key flag Z rig hn trans
  apply heavyTrim _ _ _ _ _ _ pb
  apply packetHeavy _ _ _ _ _ top _ _ s q r adj
  have cs := Fintype.card_congr eq
  simp only [Fintype.card_fun,Fintype.card_fin] at cs ⊢
  rw [cs]
  exact exponent
#print axioms instanceHeavy
end BitScale.Snake
