import SnakeBox
namespace BitScale.Snake
open Fraction Projected Projected.Array Finset
variable {H : Type} [AddCommGroup H] {P d : ℕ}
def splitAtAxis (a : Fin (d+1)) : (Fin (d+1) → H) ≃+ ((Fin d → H) × H) where
  toEquiv := (Fin.insertNthEquiv (fun _ => H) a).symm.trans (Equiv.prodComm _ _)
  map_add' := by intro x y;rfl
theorem sameExcept (a : Fin (d+1)) (x y : Fin (d+1) → H) (h : ∀ j, j ≠ a → x j = y j) :
    (splitAtAxis a x).1 = (splitAtAxis a y).1 := by
  funext i
  exact h _ (Fin.succAbove_ne a i)
def array (key : H → Fin P) (flag : H → Bool) (Z : H → Prop) (rig : Rigid Z 2) (d : ℕ) :
    ArrayData (Fin (d+1) → H) (Fin (d+1)) (Fin d → H) H where
  coords := splitAtAxis
  allowed s := ∀ j, Z (s j)
  projected x := ∀ j, Z (x j)
  projOK a s h i := h (a.succAbove i)
  noAverage := product rig _
  M := P^(d+1)
  rank := rank key flag (d+1)
  small := below key flag (d+1)
  finalRank _ _ _ := 2*(P^(d+1):ℕ)+6
  finalPos := by intros;omega
variable (key : H → Fin P) (flag : H → Bool) (Z : H → Prop) (rig : Rigid Z 2)
theorem aligned (a : Fin (d+1)) (s : Fin (d+1) → H) :
    let T := array key flag Z rig d
    T.allowed s ↔ T.projected (T.coords a s).1 ∧ Z (T.coords a s).2 := by
  constructor
  · exact fun h => ⟨fun i => h (a.succAbove i),h a⟩
  · rintro ⟨u,v⟩ i
    by_cases e : i=a
    · subst i;exact v
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    exact u j
theorem wires [Fintype H] (inj : Function.Injective key) (d : ℕ) :
    Nonempty (Wires (array key flag Z rig d)) := by
  apply allWires _ (oneToOne key flag inj (d+1))
  intro a i b
  simp [array]
def portChange {U E F : Type} (f : F ≃ E) (R : Box U E) : Box U F :=
  ⟨R.adj,fun s i => R.port s (f i)⟩
theorem portStrong {U E F : Type} [Fintype U] [Fintype E] [Fintype F]
    (f : F ≃ E) {R : Box U E} (h : Strong R d) : Strong (portChange f R) d := by
  intro D few
  obtain ⟨bad,size,path⟩ := h _ few
  refine ⟨fun s => (bad s).map f.symm.toEmbedding,fun s => ?_,?_⟩
  · rw [card_map,Fintype.card_congr f];exact size s
  · intro i j a b
    exact path (f i) (f j) (by simpa only [mem_map_equiv,Equiv.symm_symm] using a)
      (by simpa only [mem_map_equiv,Equiv.symm_symm] using b)
#print axioms aligned
#print axioms wires
end BitScale.Snake
