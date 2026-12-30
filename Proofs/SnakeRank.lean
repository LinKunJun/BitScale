import ArrayHeavy
namespace BitScale.Fraction
open Finset
variable {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
def carry (f : U ≃ V) (R : Box U E) : Box V E :=
  ⟨fun x y => R.adj (f.symm x) (f.symm y),fun b i => f (R.port b i)⟩
theorem carryStrong {d : ℕ} (f : U ≃ V) {R : Box U E} (h : Strong R d) :
    Strong (carry f R) d := by
  intro D few
  have eq := Fintype.card_congr f
  obtain ⟨bad,size,path⟩ := h (D.map f.symm.toEmbedding) (by rw [card_map,eq];exact few)
  rw [card_map,eq] at size
  refine ⟨bad,size,?_⟩
  intro e g a b
  obtain ⟨l,p,z⟩ := path e g a b
  refine ⟨l,p.map f (fun x hx => ?_) (fun x y t => ?_),eq ▸ z⟩
  · simpa only [mem_map_equiv,Equiv.symm_symm] using hx
  · simpa only [carry,Equiv.symm_apply_apply] using t
end BitScale.Fraction
namespace BitScale.Snake
variable {H : Type} {P : ℕ}
def reflect (N : ℕ) (m : Bool) (x : ℕ) := if m then N-1-x else x
def rank (key : H → Fin P) (flag : H → Bool) : (d : ℕ) → (Fin d → H) → ℕ
  | 0,_ => 0
  | d+1,x => (key (x 0)).val * P^d + reflect (P^d) (flag (x 0)) (rank key flag d (Fin.tail x))
theorem below (key : H → Fin P) (flag : H → Bool) (d : ℕ) (x : Fin d → H) :
    rank key flag d x < P^d := by
  induction d with
  | zero => simp [rank]
  | succ d ih =>
    have t := ih (Fin.tail x)
    have m := Nat.mul_le_mul_right (P^d) (show (key (x 0)).val+1 ≤ P from (key _).isLt)
    rw [Nat.add_mul,one_mul] at m
    rw [rank,pow_succ,mul_comm (P^d)]
    unfold reflect;split <;> omega
theorem firstLess (key : H → Fin P) (flag : H → Bool) {d : ℕ} (x y : Fin (d+1) → H)
    (l : key (x 0) < key (y 0)) : rank key flag _ x < rank key flag _ y := by
  have h := below key flag d (Fin.tail x)
  have m := Nat.mul_le_mul_right (P^d) (show (key (x 0)).val+1 ≤ (key (y 0)).val from l)
  rw [Nat.add_mul,one_mul] at m
  rw [rank,rank]
  unfold reflect;split <;> omega
theorem oneToOne (key : H → Fin P) (flag : H → Bool) (inj : Function.Injective key)
    (d : ℕ) : Function.Injective (rank key flag d) := by
  induction d with
  | zero => intro x y _;funext i;exact Fin.elim0 i
  | succ d ih =>
    intro x y e
    have a : x 0 = y 0 := by
      apply inj
      rcases lt_trichotomy (key (x 0)) (key (y 0)) with z|z|z
      · exact (ne_of_lt (firstLess key flag x y z) e).elim
      · exact z
      · exact (ne_of_lt (firstLess key flag y x z) e.symm).elim
    rw [rank,rank,a] at e
    have t : Fin.tail x = Fin.tail y := by
      apply ih
      have h := below key flag d (Fin.tail x)
      have u := below key flag d (Fin.tail y)
      unfold reflect at e;split at e <;> omega
    funext i
    exact Fin.cases a (fun j => congrFun t j) i
#print axioms oneToOne
end BitScale.Snake
