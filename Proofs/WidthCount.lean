import GateTree
import WidthDict
import PathsGate

namespace BitScale.Width
open Finset KleinSwap
variable {V : Type} [DecidableEq V] {G : V → V → Prop}

noncomputable def interior (G : V → V → Prop) (P W : Finset V) : Finset (V × V) := by
  classical
  exact (W ×ˢ W).filter fun e => G e.1 e.2 ∧ ¬(e.1 ∈ P ∧ e.2 ∈ P)

theorem inside (P W : Finset V) (x y : V) :
    (x,y) ∈ interior G P W ↔ (x ∈ W ∧ y ∈ W) ∧ G x y ∧ ¬(x ∈ P ∧ y ∈ P) := by
  classical
  simp [interior]

theorem edgeCount {w : ℕ} {P W : Finset V} (h : Pieces G w P W) :
    (interior G P W).card ≤ 2*w*(W \ P).card := by
  classical
  induction h with
  | leaf P =>
    have empty : interior G P P = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨x,y⟩ h
      exact ((inside _ _ _ _).mp h).2.2 ((inside _ _ _ _).mp h).1
    simp [empty]
  | join P Q L R small ql qr pl pr lr cut _ _ il ir =>
    let A := interior G Q L
    let B := interior G Q R
    let C := ((Q \ P) ×ˢ Q) ∪ (Q ×ˢ (Q \ P))
    have cc : C.card ≤ 2*w*(Q \ P).card := by
      unfold C
      apply (card_union_le _ _).trans
      rw [card_product,card_product]
      linarith only [Nat.mul_le_mul_right (Q \ P).card small]
    have cover : interior G P (P ∪ L ∪ R) ⊆ (A ∪ B) ∪ C := by
      rintro ⟨x,y⟩ e
      obtain ⟨⟨hx,hy⟩,edge,no⟩ := (inside _ _ _ _).mp e
      apply mem_union.mpr
      by_cases both : x ∈ Q ∧ y ∈ Q
      · right
        simp only [C,mem_union,mem_product,mem_sdiff]
        tauto
      · left
        rcases cut x hx y hy edge with p|l|r
        · exact (no p).elim
        · exact mem_union.mpr (.inl ((inside _ _ _ _).mpr ⟨l,edge,both⟩))
        · exact mem_union.mpr (.inr ((inside _ _ _ _).mpr ⟨r,edge,both⟩))
    apply ((card_le_card cover).trans (card_union_le _ _)).trans
    apply (Nat.add_le_add (card_union_le A B) le_rfl).trans
    apply (Nat.add_le_add (Nat.add_le_add il ir) cc).trans
    rw [← Nat.mul_add,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (Gate.massBudget ql pl pr lr)

theorem sparseWidth [Fintype V] [DecidableRel G] {t} (h : HasWidth G t) :
    Fintype.card {e : V × V // G e.1 e.2} ≤ 2*(t+1)*Fintype.card V := by
  have a := edgeCount h
  have eq : interior G ∅ univ = univ.filter (fun e : V × V => G e.1 e.2) := by
    ext e
    obtain ⟨x,y⟩ := e
    simp [inside]
  rw [eq,sdiff_empty,card_univ] at a
  simpa only [Fintype.card_subtype] using a
#print axioms sparseWidth
end BitScale.Width
