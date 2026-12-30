import SnakeDigit
namespace BitScale.Snake
open Projected Fraction
noncomputable section
open scoped Classical
variable {b Q : ℕ} [NeZero Q]

def flipEnd (z : ZMod Q) : Equiv.Perm (Fin 2) :=
  if z.val+1=Q then Equiv.swap 0 1 else Equiv.refl _
theorem lastVal (z : ZMod Q) (i : Fin 2) (hq : 2 ≤ Q) :
    (z + ((flipEnd z i).val : ZMod Q)).val =
      if z.val+1=Q then (Q-1)*i.val else z.val+i.val := by
  have g := z.val_lt
  rw [ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : (flipEnd z i).val<Q)]
  by_cases h : z.val+1=Q
  · rcases (by omega : i=0 ∨ i=1) with rfl|rfl
    · simp [flipEnd,h]
    · simp [flipEnd,h,Nat.mod_eq_of_lt g];omega
  · simp [flipEnd,h,Nat.mod_eq_of_lt (by omega : z.val+i.val<Q)]

def frontKey (u : Word b Q) (x : Prefix b Q) :=
  Fintype.equivFin (Front b Q) (front u + x.val)
theorem frontInj (u : Word b Q) : Function.Injective (frontKey u) := by
  intro x y h;exact Subtype.ext (add_left_cancel ((Fintype.equivFin _).injective h))
theorem prefixOrder (u : Word b Q) :
    ∃ e : Fin (Fintype.card (Prefix b Q)) ≃ Prefix b Q, StrictMono (fun t => frontKey u (e t)) := by
  letI := LinearOrder.lift' (frontKey u) (frontInj u)
  let e := Fintype.orderIsoFinOfCardEq (Prefix b Q) rfl
  exact ⟨e.toEquiv,fun _ _ h => e.strictMono h⟩

theorem translated (hq : 2 ≤ Q) (even : 2 ∣ Q) (u : Word b Q) :
    paired wordKey parity (Fintype.card (Prefix b Q)*2)
      (fun x : {x : Word b Q // Balanced x} => u+x.val) := by
  obtain ⟨e,mono⟩ := prefixOrder u
  let v := u none
  let f := (finProdFinEquiv.symm.trans (Equiv.prodCongr e (flipEnd v))).trans
    (Equiv.ofBijective _ (assembled (b:=b) hq))
  let N := Fintype.card (Prefix b Q)
  let z := fun i : Fin 2 => (v + ((flipEnd v i).val : ZMod Q)).val
  have key (i : Fin (N*2)) : (wordKey (u+(f i).val)).val =
      z i.modNat + Q*(frontKey u (e i.divNat)).val := rfl
  refine ⟨f,?_,?_⟩
  · intro i j ij
    change (wordKey (u+(f i).val)).val < (wordKey (u+(f j).val)).val
    rw [key,key]
    have l : i.val < j.val := ij
    rcases (show i.divNat ≤ j.divNat from Nat.div_le_div_right l.le).eq_or_lt with h|h
    · rw [h]
      have lt : i.modNat.val < j.modNat.val := by
        have a : i.val/2=j.val/2 := congrArg Fin.val h
        change i.val%2 < j.val%2;omega
      apply Nat.add_lt_add_right
      unfold z
      rw [lastVal v _ hq,lastVal v _ hq]
      split
      · exact Nat.mul_lt_mul_of_pos_left lt (by omega)
      · omega
    · have t := Nat.mul_le_mul_left Q (show (frontKey u (e i.divNat)).val+1 ≤
          (frontKey u (e j.divNat)).val from mono h)
      rw [Nat.mul_add,mul_one] at t
      have g : z i.modNat < Q := ZMod.val_lt _
      omega
  · intro i j hi hj
    have a : i.modNat = 0 := Fin.ext hi
    have c : j.modNat = 1 := Fin.ext (by change j.val%2=1;omega)
    change decide (z i.modNat%2=1) ≠ decide (z j.modNat%2=1)
    rw [a,c]
    unfold z
    rw [lastVal v _ hq,lastVal v _ hq]
    obtain ⟨q,t⟩ := even
    split <;> simp <;> omega
#print axioms translated
end
end BitScale.Snake
