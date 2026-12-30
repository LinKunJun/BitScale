import SnakeArray
namespace BitScale.Snake
open Fraction Projected Projected.Array Finset
variable {H : Type} [AddCommGroup H] [Fintype H] {P N d : ℕ}
variable (key : H → Fin P) (flag : H → Bool) (Z : H → Prop) (rig : Rigid Z 2)
def paired (key : H → Fin P) (flag : H → Bool) {X : Type} (N : ℕ) (f : X → H) :=
  ∃ e : Fin N ≃ X, StrictMono (fun t => key (f (e t))) ∧ Alternates (fun t => flag (f (e t)))
theorem rowLines (hp : 64 ≤ P) (ord : paired key flag P (id : H → H)) (d : ℕ) :
    let T := array key flag Z rig d
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (R : Box (Fin (d+1) → H) E),
      Strong R (d+1) ∧ ∀ i j, R.adj i j → ∃ a, same T a i j ∧ up T i j := by
  obtain ⟨E,fe,ne,R,_,s,g⟩ := snakeBox key flag hp (d+1) (fun _ => (id : H → H)) (fun _ => ord)
  refine ⟨E,fe,ne,R,s,?_⟩
  intro i j t
  obtain ⟨⟨a,h⟩,l⟩ := g i j t
  exact ⟨a,sameExcept _ _ _ h,l⟩

theorem cellLines [Fintype {x // Z x}] [Nonempty {x // Z x}]
    [Fintype (Shift (array key flag Z rig d))]
    (hn : 64 ≤ N) (ord : ∀ u : H, paired key flag N (fun x : {x // Z x} => u+x.val))
    (i : Fin (d+1) → H) :
    let T := array key flag Z rig d
    ∃ R : Box (Shift T) (Fin (width N ^ (d+1))),
      Strong R (d+1) ∧ ∀ j k, R.adj j k → ∃ a,
        same T a (i+j.val) (i+k.val) ∧ up T (i+j.val) (i+k.val) := by
  obtain ⟨E,fe,ne,R,card,s,g⟩ := snakeBox key flag hn (d+1)
    (fun j (x : {x // Z x}) => i j+x.val) (fun j => ord (i j))
  let f : (Fin (d+1) → {x // Z x}) ≃ Shift (array key flag Z rig d) :=
    (Equiv.subtypePiEquivPi (p:=fun _ => Z)).symm
  let p : Fin (width N ^ (d+1)) ≃ E := (Fintype.equivFinOfCardEq card).symm
  refine ⟨portChange p (carry f R),portStrong p (carryStrong f s),?_⟩
  intro j k h
  obtain ⟨⟨a,t⟩,l⟩ := g (f.symm j) (f.symm k) h
  refine ⟨a,sameExcept _ _ _ ?_,l⟩
  intro v hv
  exact congrArg (fun x : {x // Z x} => i v + x.val) (t v hv)
#print axioms cellLines
end BitScale.Snake
