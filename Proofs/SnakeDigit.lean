import SnakeLines
import InterpolationDigits
namespace BitScale.Snake
open Projected Fraction
noncomputable section
variable {b Q : ℕ} [NeZero Q]
abbrev Front (b Q : ℕ) := Digits b → ZMod Q
def front (x : Word b Q) : Front b Q := fun i => x (some i)
def wordKey (x : Word b Q) : Fin (Fintype.card (Front b Q)*Q) :=
  finProdFinEquiv (Fintype.equivFin _ (front x),⟨(x none).val,ZMod.val_lt _⟩)
def parity (x : Word b Q) := decide ((x none).val % 2 = 1)
theorem keyInj : Function.Injective (wordKey (b:=b) (Q:=Q)) := by
  intro x y h
  obtain ⟨a,c⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
  have eq := (Fintype.equivFin _).injective a
  funext i
  cases i with
  | none => exact ZMod.val_injective Q (Fin.mk.inj c)
  | some j => exact congrFun eq j
theorem keyBij : Function.Bijective (wordKey (b:=b) (Q:=Q)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨keyInj,?_⟩
  rw [Fintype.card_fin]
  have e : Word b Q ≃ ZMod Q × Front b Q := Equiv.piOptionEquivProd
  rw [Fintype.card_congr e,Fintype.card_prod,ZMod.card,mul_comm]
theorem wordPairs (even : 2 ∣ Q) :
    paired (wordKey (b:=b) (Q:=Q)) parity (Fintype.card (Front b Q)*Q) id := by
  let e := Equiv.ofBijective (wordKey (b:=b) (Q:=Q)) keyBij
  have eq (i) : wordKey (e.symm i) = i := e.apply_symm_apply i
  refine ⟨e.symm,by intro i j h;simpa only [id_eq,eq] using h,?_⟩
  have p (i) : parity (e.symm i) = decide (i.val%2=1) := by
    have h := congrArg Fin.val (eq i)
    simp only [wordKey,finProdFinEquiv_apply_val] at h
    unfold parity;rw [←h,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left even _)]
    simp
  intro i j hi h
  simp only [id_eq,p,hi,←h];simp [Nat.add_mod,hi]

def admissible (x : Front b Q) := ∃ π : Equiv.Perm (Digits b), ∀ j, (x j).val = (π j).1.val
abbrev Prefix (b Q : ℕ) := {x : Front b Q // admissible x}
open scoped Classical
def assemble (hq : 2 ≤ Q) (x : Prefix b Q) (i : Fin 2) : {x : Word b Q // Balanced x} :=
  ⟨fun j => match j with | none => (i.val : ZMod Q) | some k => x.val k,
   by
     refine ⟨?_,x.property⟩
     change ((i.val : ZMod Q).val = 0 ∨ (i.val : ZMod Q).val = 1)
     rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)];omega⟩
theorem assembled (hq : 2 ≤ Q) :
    Function.Bijective (fun p : Prefix b Q × Fin 2 => assemble hq p.1 p.2) := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    have e := congrArg Subtype.val h
    refine Prod.ext (Subtype.ext (congrArg front e)) (Fin.ext ?_)
    have a := congrArg ZMod.val (congrFun e none)
    change ((i.val:ZMod Q).val = (j.val:ZMod Q).val) at a
    rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : i.val<Q),
      Nat.mod_eq_of_lt (by omega : j.val<Q)] at a
  · rintro ⟨x,h,t⟩
    refine ⟨(⟨front x,t⟩,⟨(x none).val,by omega⟩),Subtype.ext ?_⟩
    funext i
    cases i with
    | none => exact ZMod.natCast_zmod_val _
    | some => rfl
#print axioms wordPairs
#print axioms assembled
end
end BitScale.Snake
